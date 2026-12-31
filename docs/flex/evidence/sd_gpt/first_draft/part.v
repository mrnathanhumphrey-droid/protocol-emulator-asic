// Test-only native 1-bit SDHC. Samples on CLK rises and launches
// responses and data just after rises. Simulates one sector of storage.
module part(input wire clk, input wire [7:0] line, output wire [7:0] oe, output wire [7:0] o);
  reg last_clk = 0;
  reg cmden=0, den=0, dout=1;
  reg [135:0] resp=0;
  assign oe = {3'b0,den,cmden,3'b0};
  assign o = {3'b0,dout,resp[135],3'b0};
  wire cmd = line[3];
  wire dat = line[4];
  function [6:0] crc7;
    input [119:0] word;
    integer i;
    begin
      crc7=0;
      for(i=119;i>=0;i=i-1)
        crc7=(crc7<<1) ^ ((word[i]^crc7[6]) ? 7'h09 : 7'h00);
    end
  endfunction
  function [15:0] crcstep;
    input [15:0] crc;
    input bit_in;
    begin
      crcstep=(crc<<1) ^ ((bit_in^crc[15]) ? 16'h1021 : 16'h0000);
    end
  endfunction
  reg [7:0] delay_cmd=0, nresp=0;
  task reply;
    input [39:0] body;
    input [7:0] n;
    begin
      delay_cmd<=n-1;
      resp<={body,crc7({80'b0,body}),1'b1,88'b0};
      nresp<=48;
    end
  endtask
  localparam [119:0] CID = 120'h03534453443332474fa089372418a7;
  reg [46:0] cr=0;
  reg [5:0] nc=0;
  reg [3:0] state=0;
  reg [7:0] tries=0;
  integer sdclocks=0;
  wire [5:0] index=cr[44:39];
  wire [31:0] arg=cr[38:7];
  reg [12:0] m=0;
  reg [15:0] dcrc=0;
  reg mem[0:4095];
  reg [4:0] token=0;
  reg [15:0] waitdat=0;
  localparam IDLE=0, W_START=1,W_DATA=2,W_CRC=3,W_END=4,TOKEN=5,BUSY=6,
           R_START=7,R_DATA=8,R_CRC=9,R_END=10,RELEASE=11,S_BUSY=12;
  reg [3:0] ds=IDLE;
  always @(posedge clk) begin
    last_clk<=line[2];
    if(!last_clk && line[2]) begin
      sdclocks<=sdclocks+1;
      if(delay_cmd!=0) begin
        delay_cmd<=delay_cmd-1;
        if(delay_cmd==1) cmden<=1;
      end else if(nresp!=0) begin
        nresp<=nresp-1;
        resp<=resp<<1;
        if(nresp==1) cmden<=0;
      end else if(nc!=0 || !cmd) begin
        cr<={cr[45:0],cmd};
        nc<=nc+1;
        if(nc==47) begin
          nc<=0;
          if(cmd && cr[46:45]==1 && crc7({80'b0,cr[46:7]})==cr[6:0]) begin
            case(index)
            0: if(line[7] && sdclocks>=74) begin state<=1; tries<=0; ds<=IDLE; end
            8: if(state==1 && arg[11:8]==1) begin reply({8'h08,arg},2); state<=2; end
            55: if(state==2 && arg==0) begin reply(40'h3700000120,12); state<=3; end
            41: if(state==3 && arg==32'h40ff8000) begin
               delay_cmd<=63; nresp<=48;
               resp<={8'h3f,tries>=2 ? 32'hc0ff8000 : 32'h00ff8000,8'hff,88'b0};
               tries<=tries+1;
               state<=tries>=2 ? 4:2;
            end
            2: if(state==4) begin
               delay_cmd<=4; nresp<=136;
               resp<={8'h3f,CID,crc7(CID),1'b1};
               state<=5;
            end
            3: if(state==5) begin reply(40'h0312340500,4); state<=6; end
            7: if(state==6 && arg==32'h12340000) begin
              reply(40'h0700000700,6); state<=7;
              ds<=S_BUSY; waitdat<=52;
            end
            24: if(state==7 && arg==1000000 && ds==IDLE) begin
              reply(40'h1800000900,64); ds<=W_START; waitdat<=114;
            end
            17: if(state==7 && arg==1000000 && ds==IDLE) begin
              reply(40'h1100000900,12); ds<=R_START; waitdat<=187;
            end
            default: ;
            endcase
          end
        end
      end
      if(waitdat!=0) waitdat<=waitdat-1;
      else case(ds)
        W_START: if(!dat) begin ds<=W_DATA; m<=0; dcrc<=0; end
        W_DATA: begin
           mem[m[11:0]]<=dat;
           dcrc<=crcstep(dcrc,dat); m<=m+1;
           if(m==4095) begin ds<=W_CRC; m<=0; end
        end
        W_CRC: begin
           dcrc<=crcstep(dcrc,dat); m<=m+1;
           if(m==15) ds<=W_END;
        end
        W_END: begin
           token<=dat && dcrc==0 ? 5'b00101 : 5'b01011;
           ds<=TOKEN; m<=0;
        end
        TOKEN: begin
           den<=1; dout<=token[4]; token<=token<<1;
           m<=m+1;
           if(m==4) ds<=S_BUSY;
        end
        S_BUSY: begin den<=1; dout<=0; waitdat<=243; ds<=BUSY; end
        BUSY: begin dout<=1; ds<=RELEASE; end
        R_START: begin den<=1; dout<=0; ds<=R_DATA; m<=0; dcrc<=0; end
        R_DATA: begin
           dout<=mem[m[11:0]]; dcrc<=crcstep(dcrc,mem[m[11:0]]); m<=m+1;
           if(m==4095) begin ds<=R_CRC; m<=0; end
        end
        R_CRC: begin
           dout<=dcrc[15]; dcrc<=dcrc<<1; m<=m+1;
           if(m==15) ds<=R_END;
        end
        R_END: begin dout<=1; ds<=RELEASE; end
        RELEASE: begin den<=0; ds<=IDLE; end
        default: ;
      endcase
    end
  end
endmodule
