import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range989J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (660 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range989J1Table : List Erdos1011PriceWitness := [
  ⟨989, 660, 3, 6, 94⟩,
  ⟨989, 704, 3, 6, 82⟩,
  ⟨989, 708, 3, 6, 94⟩,
  ⟨989, 712, 2, 8, 88⟩,
  ⟨989, 720, 3, 8, 94⟩,
  ⟨989, 768, 3, 6, 66⟩,
  ⟨989, 769, 3, 6, 82⟩,
  ⟨989, 772, 3, 6, 82⟩,
  ⟨989, 773, 3, 8, 94⟩,
  ⟨989, 776, 3, 8, 78⟩,
  ⟨989, 777, 2, 8, 88⟩,
  ⟨989, 784, 3, 6, 82⟩,
  ⟨989, 785, 3, 6, 94⟩,
  ⟨989, 788, 3, 6, 94⟩,
  ⟨989, 832, 3, 6, 82⟩,
  ⟨989, 836, 3, 6, 94⟩,
  ⟨989, 840, 2, 8, 88⟩,
  ⟨989, 848, 3, 8, 94⟩,
  ⟨989, 896, 2, 8, 78⟩,
  ⟨989, 897, 2, 8, 82⟩,
  ⟨989, 900, 2, 8, 84⟩,
  ⟨989, 904, 2, 8, 76⟩,
  ⟨989, 912, 2, 8, 84⟩,
  ⟨989, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L7Range989J1Keys : erdos1011PriceS10A4L7Range989J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range989J1Domain 989 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range989J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range989J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range989J1 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 660 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range989J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range989J1Keys erdos1011PriceS10A4L7Range989J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range989J1
