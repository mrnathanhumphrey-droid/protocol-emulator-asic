// TPI responsive model for the subset used by the signature reader
module part(input wire clk, input wire [7:0] line, output wire [7:0] oe, output wire [7:0] o);
    // approximate pull-up delays on rising edges
    reg [59:0] clkd=0,datad=0;
    wire sclk=line[2] && (&clkd);
    wire sdata=line[3] && (&datad);
    reg lastclk=0;
    wire rise=sclk&&!lastclk, fall=!sclk&&lastclk;
    wire rst=line[4];
    reg [9:0] reset_len=0;
    reg [4:0] enabling=0;
    reg [3:0] count=0;
    reg [10:0] rx=0;
    wire [7:0] b=rx[8:1];
    reg [7:0] guard=0;
    reg [3:0] sending=0;
    reg [11:0] tx=0;
    reg driving=0, bit_out=1;
    assign oe = driving ? 8'h08 : 0;
    assign o = bit_out ? 8'h08 : 0;
    reg [7:0] cmd=0;
    reg [63:0] key=0;
    reg [3:0] keylen=0;
    reg [15:0] ptr=0;
    reg nvm=0;
    reg error=0;

    task reply(input [7:0] data);
    begin
        guard<=130;
        sending<=12;
        tx<={2'b11,^data,data,1'b0};
    end
    endtask
    always @(posedge clk) begin
        clkd <= {clkd[58:0],line[2]};
        datad <= {datad[58:0],line[3]};
        lastclk<=sclk;
        if(rst) begin
            reset_len<=0;
            enabling<=0;
            count<=0;
            driving<=0;
            sending<=0;
            guard<=0;
            cmd<=0;
            error<=0;
            ptr<=0;
            keylen<=0;
            key<=0;
        end else begin
            if(reset_len<1023) reset_len<=reset_len+1;
            if(fall) begin
                if(guard!=0) guard<=guard-1;
                else if(sending!=0) begin
                    driving<=!tx[0] || !bit_out;
                    bit_out<=tx[0];
                    tx<={1'b1,tx[11:1]};
                    sending<=sending-1;
                end else driving<=0;
            end
            if(rise) begin
                if(enabling<16) begin
                    if(sdata && reset_len>=24) enabling<=enabling+1;
                    else error<=1;
                end else if(sending!=0 || driving) begin
                    if(!driving && !sdata) error<=1;
                end else if(!error) begin
                    if(count==0) begin
                        if(!sdata) begin
                            count<=1;
                            rx<=0;
                        end
                    end else if(count<11) begin
                        rx[count]<=sdata;
                        count<=count+1;
                    end else begin
                        count<=0;
                        if(!sdata || !rx[10] || (^rx[9:1])) error<=1;
                        else if(cmd==8'he0) begin
                            key<={b,key[63:8]};
                            keylen<=keylen+1;
                            if(keylen==7) begin
                                cmd<=0;
                                nvm<=({b,key[63:8]}==64'h1289ab45cdd888ff);
                            end
                        end else if(cmd!=0) begin
                            cmd<=0;
                            case(cmd)
                            8'h68:ptr[7:0]<=b;
                            8'h69:ptr[15:8]<=b;
                            8'hc0:if(b==0) nvm<=0;
                            default:error<=1;
                            endcase
                        end else begin
                            case(b)
                            8'h8f: reply(8'h80);
                            8'h80: reply(nvm?8'h02:8'h00);
                            8'he0,8'h68,8'h69,8'hc0: begin cmd<=b; keylen<=0; end
                            8'h24: begin
                                if(!nvm) error<=1;
                                else case(ptr)
                                16'h3fc0:reply(8'h1e);
                                16'h3fc1:reply(8'h90);
                                16'h3fc2:reply(8'h03);
                                default:error<=1;
                                endcase
                                ptr<=ptr+1;
                            end
                            default:error<=1;
                            endcase
                        end
                    end
                end
            end
        end
    end
endmodule
