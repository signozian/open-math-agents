// Scan every digit a second time, tracking the two largest partial
// quotients and conservative bounds for each possible denominator.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <array>
#include <cstdint>
#include <algorithm>
using U = std::uint64_t;
using Wide=__uint128_t;

struct Input{
    FILE* file;
    std::array<unsigned char,65536> block{};
    std::size_t i=0,n=0;
    int read(){
        if(i==n){
            i=0;
            n=std::fread(block.data(),1,block.size(),file);
            if(!n)return -1;
        }
        return block[i++];
    }
    U next(){
        int t=read();
        if(t<0)return 0;
        U result=0, power=1;
        while(t>=128){
            result+=(t-128)*power;
            assert(power<(U(1)<<56));
            t=read();
            power*=128;
        }
        assert(t>0);
        result+=power*t;
        assert(result<(U(1)<<60));
        return result;
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    Input input{std::fopen(argv[1],"rb")};
    if(!input.file)return 2;
    U top=0,second=0,n=0,tpos=0,pos2=0,previous=0,current=1,scale=0,rate=0,sum=0;
    U highPrev=0, highCur=1, lost=0;
    U packet=0,packetindex=0;
    U arc=0,arcindex=0;
    U old=0, cur=1, peakparity=0, priceparity=0;
    U firstNum=0,firstDen=1,firstAt=0,secondNum=0,secondDen=1,secondAt=0;
    U best=0,step=0,rank=0,weight=0,quotient=0,topbits=0;
    while(U a=input.next()){
        U b=scale+64-__builtin_clzll(current);
        U hi=lost+64-__builtin_clzll(highCur);
        ++n;
        if(a>top){second=top;pos2=tpos;top=a;tpos=n;topbits=b;peakparity=cur;assert(b==hi);}
        else if(a>second){second=a;pos2=n;}
        // Use a lower estimate for bit length and the upper bound
        // a+2 for the reciprocal product, so these ratios bound every
        // candidate at or after the indicated convergent.
        if(Wide(a+2)*firstDen>Wide(firstNum)*b) {
            secondNum=firstNum; secondDen=firstDen; secondAt=firstAt;
            firstNum=a+2; firstDen=b; firstAt=n; priceparity=cur;
            assert(b==hi);
        } else if(Wide(a+2)*secondDen>Wide(secondNum)*b) {
            secondNum=a+2; secondDen=b; secondAt=n;
        }
        U nextbit=(a*cur+old)%2;old=cur;cur=nextbit;
        U bound=(a+3+b-1)/b;
        if(bound>best){best=bound;step=n;weight=b;quotient=a;assert(b==hi);}
        assert(sum<(U(1)<<62));
        sum+=a;
        assert(n<(U(1)<<40));
        U value=(sum+8*n+4*b-1)/(4*b);
        if(value>packet){packet=value;packetindex=n;}
        U arcval=(sum+n+17+4*b-1)/(4*b);
        if(arcval>arc){arc=arcval;arcindex=n;}
        U r=(sum+b-1)/b;
        if(r>rate){rate=r;rank=n;}
        Wide q=Wide(current)*a+previous;
        previous=current;
        // Truncate only in whole groups of twelve bits.
        while(q>=(Wide(1)<<60)){q>>=12;previous>>=12;scale+=12;}
        current=U(q);
        Wide high=Wide(a)*highCur+highPrev;
        highPrev=highCur;
        while(high>=(Wide(1)<<60)){
            high=(high+4095)>>12;
            highPrev=(highPrev+4095)>>12;
            lost+=12;
        }
        highCur=U(high);
        assert(b<=hi);
    }
    assert(!std::ferror(input.file) && !std::fclose(input.file));
    std::cout<<"count,largest,index,denominator_bits,second,index2,cost,at,weight,quotient,sum,sum_price,sum_at,packet_cost,packet_index,arc_cost,arc_index,peak_parity,price_parity,top_num,top_den,top_at,runner_num,runner_den,runner_at\n"
             <<n<<","<<top<<","<<tpos<<","<<topbits<<","<<second<<","<<pos2<<","
             <<best<<","<<step<<","<<weight<<","<<quotient<<","<<sum
             <<","<<rate<<","<<rank<<","<<packet<<","<<packetindex<<","<<arc<<","<<arcindex<<","
             <<peakparity<<","<<priceparity<<","<<firstNum<<","<<firstDen<<","<<firstAt
             <<","<<secondNum<<","<<secondDen<<","<<secondAt<<"\n";
}
