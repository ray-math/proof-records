import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eq_rows_of_groups
    (ell alpha allow emax R J t W smax : Nat) (Good : Erdos1011Row → Prop)
    (hBase : ∀ r ∈ erdos1011LPRows 8 ell alpha allow emax 0 R J t, Good r)
    (hAk : ∀ r ∈ erdos1011S8EqGroupAk ell alpha allow R J W smax, Good r)
    (hDc : ∀ r ∈ erdos1011S8EqGroupDc ell alpha allow R J W smax, Good r)
    (hCov : ∀ r ∈ erdos1011S8EqGroupCov ell alpha allow R J W smax, Good r)
    (hRain : ∀ r ∈ erdos1011S8EqGroupRain ell alpha allow R J W smax, Good r)
    (hPsub : ∀ r ∈ erdos1011S8EqGroupPsub ell alpha allow R J W smax, Good r)
    (hPdom : ∀ r ∈ erdos1011S8EqGroupPdom ell alpha allow R J W smax, Good r)
    (hPmin : ∀ r ∈ erdos1011S8EqGroupPmin ell alpha allow R J W smax, Good r)
    (hBcov : ∀ r ∈ erdos1011S8EqGroupBcov ell alpha allow R J W smax, Good r)
    (hExc : ∀ r ∈ erdos1011S8EqGroupExc ell alpha allow R J W smax, Good r)
    (hQcov : ∀ r ∈ erdos1011S8EqGroupQcov ell alpha allow R J W smax, Good r)
    (hQcrit : ∀ r ∈ erdos1011S8EqGroupQcrit ell alpha allow R J W smax, Good r)
    (hTail : ∀ r ∈ erdos1011S8EqGroupTail ell alpha allow R J W smax, Good r)
    (hSingcap : ∀ r ∈ erdos1011S8EqGroupSingcap ell alpha allow R J W smax, Good r)
    (hPriceW : ∀ r ∈ erdos1011S8EqGroupPriceW ell alpha allow R J W smax, Good r)
    : ∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax, Good r := by
  intro r hr
  unfold erdos1011S8EqRows at hr
  rw [erdos1011_s8eq_eqRows_groups] at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with hmBase | hmAk | hmDc | hmCov | hmRain | hmPsub | hmPdom | hmPmin | hmBcov | hmExc | hmQcov | hmQcrit | hmTail | hmSingcap | hmPriceW
  · exact hBase r hmBase
  · exact hAk r hmAk
  · exact hDc r hmDc
  · exact hCov r hmCov
  · exact hRain r hmRain
  · exact hPsub r hmPsub
  · exact hPdom r hmPdom
  · exact hPmin r hmPmin
  · exact hBcov r hmBcov
  · exact hExc r hmExc
  · exact hQcov r hmQcov
  · exact hQcrit r hmQcrit
  · exact hTail r hmTail
  · exact hSingcap r hmSingcap
  · exact hPriceW r hmPriceW
