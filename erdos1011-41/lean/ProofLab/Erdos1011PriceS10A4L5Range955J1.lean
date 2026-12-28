import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range955J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (649 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range955J1Table : List Erdos1011PriceWitness := [
  ⟨955, 649, 3, 8, 102⟩,
  ⟨955, 650, 4, 8, 104⟩,
  ⟨955, 656, 4, 8, 90⟩,
  ⟨955, 658, 3, 8, 102⟩,
  ⟨955, 672, 3, 8, 90⟩,
  ⟨955, 673, 3, 8, 94⟩,
  ⟨955, 674, 3, 8, 100⟩,
  ⟨955, 680, 3, 8, 100⟩,
  ⟨955, 688, 3, 8, 94⟩,
  ⟨955, 768, 4, 6, 70⟩,
  ⟨955, 769, 4, 8, 90⟩,
  ⟨955, 770, 4, 6, 90⟩,
  ⟨955, 776, 4, 6, 90⟩,
  ⟨955, 777, 3, 8, 102⟩,
  ⟨955, 778, 4, 8, 104⟩,
  ⟨955, 784, 4, 8, 90⟩,
  ⟨955, 786, 3, 8, 102⟩,
  ⟨955, 800, 3, 8, 90⟩,
  ⟨955, 801, 3, 8, 94⟩,
  ⟨955, 802, 3, 8, 100⟩,
  ⟨955, 808, 3, 8, 100⟩,
  ⟨955, 816, 3, 8, 94⟩,
  ⟨955, 896, 3, 8, 90⟩,
  ⟨955, 897, 3, 8, 94⟩,
  ⟨955, 898, 3, 8, 100⟩,
  ⟨955, 904, 3, 8, 100⟩,
  ⟨955, 912, 3, 8, 94⟩,
  ⟨955, 928, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range955J1Keys : erdos1011PriceS10A4L5Range955J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range955J1Domain 955 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range955J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range955J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range955J1 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 649 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range955J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range955J1Keys erdos1011PriceS10A4L5Range955J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range955J1
