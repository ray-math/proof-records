import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range951J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (660 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range951J1Table : List Erdos1011PriceWitness := [
  ⟨951, 660, 3, 8, 94⟩,
  ⟨951, 672, 3, 6, 82⟩,
  ⟨951, 673, 3, 8, 94⟩,
  ⟨951, 674, 2, 8, 88⟩,
  ⟨951, 676, 3, 6, 94⟩,
  ⟨951, 768, 3, 6, 66⟩,
  ⟨951, 769, 3, 6, 82⟩,
  ⟨951, 770, 3, 8, 78⟩,
  ⟨951, 772, 3, 6, 82⟩,
  ⟨951, 773, 3, 6, 94⟩,
  ⟨951, 784, 3, 6, 82⟩,
  ⟨951, 785, 3, 6, 94⟩,
  ⟨951, 786, 2, 8, 88⟩,
  ⟨951, 788, 3, 8, 94⟩,
  ⟨951, 800, 3, 6, 82⟩,
  ⟨951, 801, 3, 8, 94⟩,
  ⟨951, 802, 2, 8, 88⟩,
  ⟨951, 804, 3, 6, 94⟩,
  ⟨951, 896, 2, 8, 78⟩,
  ⟨951, 897, 2, 8, 84⟩,
  ⟨951, 898, 2, 8, 76⟩,
  ⟨951, 900, 2, 8, 84⟩,
  ⟨951, 912, 2, 8, 82⟩,
  ⟨951, 928, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L7Range951J1Keys : erdos1011PriceS10A4L7Range951J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range951J1Domain 951 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range951J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range951J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range951J1 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 660 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range951J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range951J1Keys erdos1011PriceS10A4L7Range951J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range951J1
