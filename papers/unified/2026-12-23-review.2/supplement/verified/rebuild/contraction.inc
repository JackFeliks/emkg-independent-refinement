    result[0]=q;result[1]=b;result[2]=d;
    if(old){
        double u[D]={};
        for(int i=0;i<n;++i)u[i%D]=std::max(u[i%D],rhs[i]+1e-25);
        for(int it=0;it<160;++it){
            double v[D]={},worst=0;
            for(int i=0;i<n;++i){
                double t=rhs[i];
                for(int j=0;j<D;++j)t+=C[i][j]*u[j];
                v[i%D]=std::max(v[i%D],1.001*t+1e-25);
                if(!(t<=r*w[i%D]))return 5;
                worst=std::max(worst,t/u[i%D]);
            }
            if(worst<.99999){
                bool ok=true;
                double gamma=0,out=0;
                for(int i=0;i<n;++i){
                    I t{};
                    for(int j=0;j<D;++j)t+=I(C[i][j])*u[j];
                    if((t+I(rhs[i])).u>u[i%D] || u[i%D]>(I(r)*w[i%D]).l)ok=false;
                    gamma=std::max(gamma,(t/u[i%D]).u);
                    out=std::max(out,(I(u[i%D])/w[i%D]).u);
                }
                if(ok && gamma<1){
                    result[3]=gamma;result[4]=out;result[5]=it;
                    std::copy(u,u+D,result+6);
                    return 0;
                }
            }
            std::copy(v,v+D,u);
        }
        return 6;
    }
    return 0;
