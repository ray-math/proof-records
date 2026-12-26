import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range958J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (784 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range958J1Table : List Erdos1011PriceWitness := [
  ⟨958, 784, 3, 6, 75⟩,
  ⟨958, 786, 3, 8, 87⟩,
  ⟨958, 788, 3, 8, 86⟩,
  ⟨958, 800, 3, 6, 74⟩,
  ⟨958, 802, 3, 6, 86⟩,
  ⟨958, 804, 3, 8, 87⟩,
  ⟨958, 808, 3, 8, 87⟩,
  ⟨958, 896, 3, 6, 75⟩,
  ⟨958, 898, 2, 8, 86⟩,
  ⟨958, 900, 2, 8, 82⟩,
  ⟨958, 904, 2, 8, 84⟩,
  ⟨958, 912, 2, 8, 82⟩,
  ⟨958, 928, 2, 8, 86⟩]

theorem erdos1011PriceS10A4L7Range958J1Keys : erdos1011PriceS10A4L7Range958J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range958J1Domain 958 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range958J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range958J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range958J1 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 784 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range958J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range958J1Keys erdos1011PriceS10A4L7Range958J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range958J1
