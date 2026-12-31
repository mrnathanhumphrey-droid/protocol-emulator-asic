// Simple test peer for two AM2302 reads. Only drive low. Change the
// answer after the first read, including a sign bit in the second.
module part(input wire clk, input wire [7:0] line,
            output wire [7:0] oe, output wire [7:0] o);
    localparam IDLE=0, DELAY=1, ACK_LO=2, ACK_HI=3, BIT_LO=4,
               BIT_HI=5, STOP=6, CONVERT=7;
    reg [2:0] state = IDLE;
    reg [27:0] timer = 0;
    reg [5:0] pos = 0;
    reg fresh = 0;
    wire [39:0] data = fresh ? 40'h0339806521 : 40'h028c015fee;
    assign oe = (state==ACK_LO || state==BIT_LO || state==STOP) ? 8'h08 : 0;
    assign o = 0;
    always @(posedge clk) begin
        if (state==IDLE) begin
            if (!line[3]) timer <= timer + 1;
            else if (timer>=60000 && timer<=600000) begin
                timer <= (fresh ? 40 : 20)*60 - 1;
                state <= DELAY;
            end else timer <= 0;
        end else if (timer != 0) timer <= timer - 1;
        else case(state)
            DELAY: begin state<=ACK_LO; timer<=80*60-1; end
            ACK_LO: begin state<=ACK_HI; timer<=80*60-1; end
            ACK_HI: begin state<=BIT_LO; timer<=50*60-1; pos<=39; end
            BIT_LO: begin
                state<=BIT_HI;
                timer<=(data[pos] ? 70 : (pos[0]?26:28))*60-1;
            end
            BIT_HI: begin
                if (pos==0) state<=STOP;
                else begin state<=BIT_LO; pos<=pos-1; end
                timer<=50*60-1;
            end
            STOP: begin state<=CONVERT; timer<=120000000-1; end
            CONVERT: begin state<=IDLE; fresh<=1; end
        endcase
    end
endmodule
