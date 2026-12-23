static void check_box(const State& x){
    for(size_t j=0;j<x.size();j+=D){
        const I* a=&x[j];
        I det=a[0]*a[1]-a[3]*a[3];
        I tm=a[4]*a[4]-(a[0]*a[5]*a[5]+2.*a[3]*a[5]*a[6]+a[1]*a[6]*a[6]);
        if(std::min({a[0].l,det.l,a[2].l,a[4].l,tm.l})<=0)
            throw std::domain_error("chart");
    }
}
