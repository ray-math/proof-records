import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range951J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (645 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range951J1Table : List Erdos1011PriceWitness := [
  ⟨951, 645, 3, 8, 102⟩,
  ⟨951, 656, 4, 6, 90⟩,
  ⟨951, 658, 3, 8, 102⟩,
  ⟨951, 660, 4, 8, 104⟩,
  ⟨951, 672, 3, 8, 90⟩,
  ⟨951, 673, 3, 8, 94⟩,
  ⟨951, 674, 3, 8, 94⟩,
  ⟨951, 676, 3, 8, 100⟩,
  ⟨951, 688, 3, 8, 100⟩,
  ⟨951, 768, 4, 6, 70⟩,
  ⟨951, 769, 4, 8, 90⟩,
  ⟨951, 770, 4, 8, 90⟩,
  ⟨951, 772, 4, 6, 90⟩,
  ⟨951, 773, 3, 8, 102⟩,
  ⟨951, 784, 4, 6, 90⟩,
  ⟨951, 786, 3, 8, 102⟩,
  ⟨951, 788, 4, 8, 104⟩,
  ⟨951, 800, 3, 8, 90⟩,
  ⟨951, 801, 3, 8, 94⟩,
  ⟨951, 802, 3, 8, 94⟩,
  ⟨951, 804, 3, 8, 100⟩,
  ⟨951, 816, 3, 8, 100⟩,
  ⟨951, 896, 3, 8, 90⟩,
  ⟨951, 897, 3, 8, 94⟩,
  ⟨951, 898, 3, 8, 94⟩,
  ⟨951, 900, 3, 8, 100⟩,
  ⟨951, 912, 3, 8, 100⟩,
  ⟨951, 928, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range951J1Keys : erdos1011PriceS10A4L5Range951J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range951J1Domain 951 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range951J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range951J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range951J1 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 645 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range951J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range951J1Keys erdos1011PriceS10A4L5Range951J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range951J1
