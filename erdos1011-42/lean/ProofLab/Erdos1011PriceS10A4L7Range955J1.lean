import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range955J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (658 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range955J1Table : List Erdos1011PriceWitness := [
  ⟨955, 658, 2, 8, 88⟩,
  ⟨955, 672, 3, 6, 82⟩,
  ⟨955, 673, 3, 8, 94⟩,
  ⟨955, 674, 3, 6, 94⟩,
  ⟨955, 680, 3, 6, 94⟩,
  ⟨955, 768, 3, 6, 66⟩,
  ⟨955, 769, 3, 6, 82⟩,
  ⟨955, 770, 3, 6, 82⟩,
  ⟨955, 776, 3, 6, 82⟩,
  ⟨955, 777, 3, 6, 94⟩,
  ⟨955, 778, 3, 8, 94⟩,
  ⟨955, 784, 3, 8, 78⟩,
  ⟨955, 785, 2, 8, 88⟩,
  ⟨955, 786, 2, 8, 88⟩,
  ⟨955, 800, 3, 6, 82⟩,
  ⟨955, 801, 3, 8, 94⟩,
  ⟨955, 802, 3, 6, 94⟩,
  ⟨955, 808, 3, 6, 94⟩,
  ⟨955, 896, 2, 8, 78⟩,
  ⟨955, 897, 2, 8, 82⟩,
  ⟨955, 898, 2, 8, 82⟩,
  ⟨955, 904, 2, 8, 84⟩,
  ⟨955, 912, 2, 8, 76⟩,
  ⟨955, 928, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range955J1Keys : erdos1011PriceS10A4L7Range955J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range955J1Domain 955 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range955J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range955J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range955J1 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 658 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range955J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range955J1Keys erdos1011PriceS10A4L7Range955J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range955J1
