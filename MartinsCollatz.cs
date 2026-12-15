using System;
using System.Numerics;
public static class MartinsCollatz {
    static BigInteger C(BigInteger n) => n.IsEven ? n/2 : 3*n+1;
    static void Check(BigInteger a,int L) {
        if(a<1 || L<0) throw new ArgumentOutOfRangeException();
    }
    public static int Sobrevivencia(BigInteger a,int L) {
        Check(a,L); int s=1,t=0;
        for(int k=0;k<L;k++) {
            s*=1-(int)(1/a); t+=s; a=C(a);
        } return t;
    }
    public static int Absorcao(BigInteger a,int L) {
        Check(a,L); int t=0;
        for(int k=0;k<L;k++) {
            t+=1-(int)(1/a); a=C(a)-3*(1/a);
        } return t;
    }
    static int H(BigInteger a,int k) {
        BigInteger end=BigInteger.One<<k;
        for(BigInteger mask=0;mask<end;mask++) {
            BigInteger N=a,d=1; bool ok=true;
            for(int j=0;j<k;j++) {
                int b=(int)((mask>>j)&1);
                if((N-d*b)%(2*d)!=0) {ok=false;break;}
                N=(b==0?N:6*N)+2*b*d; d*=2;
            }
            if(ok && N==d) return 1;
        } return 0;
    }
    public static int Paridades(BigInteger a,int L) {
        Check(a,L); int s=1,t=0;
        for(int k=0;k<L;k++) {
            s*=1-H(a,k); t+=s; if(s==0) break;
        } return t;
    }
    public static double Geradora(BigInteger a,int L,double z) {
        Check(a,L);
        if(!(z>=0 && z<1)) throw new ArgumentOutOfRangeException();
        double g=0,w=1;
        for(int k=0;k<L && a!=1;k++) {
            g+=w; w*=z; a=C(a);
        } return g;
    }
    public static double Transferencia(BigInteger a,int L,double z)
        => (1-z)*Geradora(a,L,z);
    public static int? Tempo(BigInteger a,int L) {
        Check(a,L); int k=0;
        while(a!=1 && k<L) {a=C(a);k++;}
        return a==1 ? k : (int?)null;
    }
}
