import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range987J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (658 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range987J1Table : List Erdos1011PriceWitness := [
  ⟨987, 658, 3, 6, 94⟩,
  ⟨987, 704, 3, 6, 82⟩,
  ⟨987, 706, 3, 6, 94⟩,
  ⟨987, 712, 3, 6, 94⟩,
  ⟨987, 720, 3, 8, 94⟩,
  ⟨987, 768, 3, 6, 66⟩,
  ⟨987, 769, 3, 8, 78⟩,
  ⟨987, 770, 3, 6, 82⟩,
  ⟨987, 776, 3, 6, 82⟩,
  ⟨987, 777, 2, 8, 88⟩,
  ⟨987, 778, 3, 8, 94⟩,
  ⟨987, 784, 3, 6, 82⟩,
  ⟨987, 785, 2, 8, 88⟩,
  ⟨987, 786, 3, 6, 94⟩,
  ⟨987, 832, 3, 6, 82⟩,
  ⟨987, 834, 3, 6, 94⟩,
  ⟨987, 840, 3, 6, 94⟩,
  ⟨987, 848, 3, 8, 94⟩,
  ⟨987, 896, 2, 8, 78⟩,
  ⟨987, 897, 2, 8, 76⟩,
  ⟨987, 898, 2, 8, 84⟩,
  ⟨987, 904, 2, 8, 82⟩,
  ⟨987, 912, 2, 8, 82⟩,
  ⟨987, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range987J1Keys : erdos1011PriceS10A4L7Range987J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range987J1Domain 987 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range987J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range987J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range987J1 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 658 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range987J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range987J1Keys erdos1011PriceS10A4L7Range987J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range987J1
