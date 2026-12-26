import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range958J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (650 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range958J1Table : List Erdos1011PriceWitness := [
  ⟨958, 650, 3, 8, 102⟩,
  ⟨958, 656, 4, 6, 90⟩,
  ⟨958, 658, 4, 8, 104⟩,
  ⟨958, 660, 3, 8, 102⟩,
  ⟨958, 672, 3, 8, 90⟩,
  ⟨958, 674, 3, 8, 100⟩,
  ⟨958, 676, 3, 8, 94⟩,
  ⟨958, 680, 3, 8, 94⟩,
  ⟨958, 688, 3, 8, 100⟩,
  ⟨958, 768, 4, 6, 70⟩,
  ⟨958, 770, 4, 6, 90⟩,
  ⟨958, 772, 4, 8, 90⟩,
  ⟨958, 776, 4, 8, 90⟩,
  ⟨958, 778, 3, 8, 102⟩,
  ⟨958, 784, 4, 6, 90⟩,
  ⟨958, 786, 4, 8, 104⟩,
  ⟨958, 788, 3, 8, 102⟩,
  ⟨958, 800, 3, 8, 90⟩,
  ⟨958, 802, 3, 8, 100⟩,
  ⟨958, 804, 3, 8, 94⟩,
  ⟨958, 808, 3, 8, 94⟩,
  ⟨958, 816, 3, 8, 100⟩,
  ⟨958, 896, 3, 8, 90⟩,
  ⟨958, 898, 3, 8, 100⟩,
  ⟨958, 900, 3, 8, 94⟩,
  ⟨958, 904, 3, 8, 94⟩,
  ⟨958, 912, 3, 8, 100⟩,
  ⟨958, 928, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range958J1Keys : erdos1011PriceS10A4L5Range958J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range958J1Domain 958 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range958J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range958J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range958J1 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 650 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range958J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range958J1Keys erdos1011PriceS10A4L5Range958J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range958J1
