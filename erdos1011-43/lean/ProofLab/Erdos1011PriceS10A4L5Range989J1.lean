import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range989J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (648 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range989J1Table : List Erdos1011PriceWitness := [
  ⟨989, 648, 4, 8, 90⟩,
  ⟨989, 649, 3, 8, 102⟩,
  ⟨989, 656, 4, 8, 90⟩,
  ⟨989, 660, 3, 8, 102⟩,
  ⟨989, 704, 3, 8, 90⟩,
  ⟨989, 705, 3, 8, 100⟩,
  ⟨989, 708, 3, 8, 100⟩,
  ⟨989, 712, 3, 8, 94⟩,
  ⟨989, 720, 3, 8, 94⟩,
  ⟨989, 768, 4, 6, 70⟩,
  ⟨989, 769, 4, 6, 90⟩,
  ⟨989, 772, 4, 6, 90⟩,
  ⟨989, 773, 4, 8, 104⟩,
  ⟨989, 776, 4, 8, 90⟩,
  ⟨989, 777, 3, 8, 102⟩,
  ⟨989, 784, 4, 8, 90⟩,
  ⟨989, 788, 3, 8, 102⟩,
  ⟨989, 832, 3, 8, 90⟩,
  ⟨989, 833, 3, 8, 100⟩,
  ⟨989, 836, 3, 8, 100⟩,
  ⟨989, 840, 3, 8, 94⟩,
  ⟨989, 848, 3, 8, 94⟩,
  ⟨989, 896, 3, 8, 90⟩,
  ⟨989, 897, 3, 8, 100⟩,
  ⟨989, 900, 3, 8, 100⟩,
  ⟨989, 904, 3, 8, 94⟩,
  ⟨989, 912, 3, 8, 94⟩,
  ⟨989, 960, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range989J1Keys : erdos1011PriceS10A4L5Range989J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range989J1Domain 989 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range989J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range989J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range989J1 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 648 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range989J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range989J1Keys erdos1011PriceS10A4L5Range989J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range989J1
