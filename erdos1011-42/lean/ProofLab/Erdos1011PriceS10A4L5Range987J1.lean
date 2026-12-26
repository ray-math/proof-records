import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range987J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (649 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range987J1Table : List Erdos1011PriceWitness := [
  ⟨987, 649, 3, 8, 102⟩,
  ⟨987, 650, 4, 8, 104⟩,
  ⟨987, 656, 4, 8, 90⟩,
  ⟨987, 658, 3, 8, 102⟩,
  ⟨987, 704, 3, 8, 90⟩,
  ⟨987, 705, 3, 8, 94⟩,
  ⟨987, 706, 3, 8, 100⟩,
  ⟨987, 712, 3, 8, 100⟩,
  ⟨987, 720, 3, 8, 94⟩,
  ⟨987, 768, 4, 6, 70⟩,
  ⟨987, 769, 4, 8, 90⟩,
  ⟨987, 770, 4, 6, 90⟩,
  ⟨987, 776, 4, 6, 90⟩,
  ⟨987, 777, 3, 8, 102⟩,
  ⟨987, 778, 4, 8, 104⟩,
  ⟨987, 784, 4, 8, 90⟩,
  ⟨987, 786, 3, 8, 102⟩,
  ⟨987, 832, 3, 8, 90⟩,
  ⟨987, 833, 3, 8, 94⟩,
  ⟨987, 834, 3, 8, 100⟩,
  ⟨987, 840, 3, 8, 100⟩,
  ⟨987, 848, 3, 8, 94⟩,
  ⟨987, 896, 3, 8, 90⟩,
  ⟨987, 897, 3, 8, 94⟩,
  ⟨987, 898, 3, 8, 100⟩,
  ⟨987, 904, 3, 8, 100⟩,
  ⟨987, 912, 3, 8, 94⟩,
  ⟨987, 960, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range987J1Keys : erdos1011PriceS10A4L5Range987J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range987J1Domain 987 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range987J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range987J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range987J1 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 649 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range987J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range987J1Keys erdos1011PriceS10A4L5Range987J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range987J1
