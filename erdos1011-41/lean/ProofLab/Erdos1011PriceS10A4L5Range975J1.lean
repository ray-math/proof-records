import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range975J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (645 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range975J1Table : List Erdos1011PriceWitness := [
  ⟨975, 645, 3, 8, 102⟩,
  ⟨975, 648, 4, 6, 90⟩,
  ⟨975, 649, 4, 8, 104⟩,
  ⟨975, 650, 3, 8, 102⟩,
  ⟨975, 704, 3, 8, 90⟩,
  ⟨975, 705, 3, 8, 100⟩,
  ⟨975, 706, 3, 8, 94⟩,
  ⟨975, 708, 3, 8, 94⟩,
  ⟨975, 712, 3, 8, 100⟩,
  ⟨975, 768, 4, 6, 70⟩,
  ⟨975, 769, 4, 6, 90⟩,
  ⟨975, 770, 4, 8, 90⟩,
  ⟨975, 772, 4, 8, 90⟩,
  ⟨975, 773, 3, 8, 102⟩,
  ⟨975, 776, 4, 6, 90⟩,
  ⟨975, 777, 4, 8, 104⟩,
  ⟨975, 778, 3, 8, 102⟩,
  ⟨975, 832, 3, 8, 90⟩,
  ⟨975, 833, 3, 8, 100⟩,
  ⟨975, 834, 3, 8, 94⟩,
  ⟨975, 836, 3, 8, 94⟩,
  ⟨975, 840, 3, 8, 100⟩,
  ⟨975, 896, 3, 8, 90⟩,
  ⟨975, 897, 3, 8, 100⟩,
  ⟨975, 898, 3, 8, 94⟩,
  ⟨975, 900, 3, 8, 94⟩,
  ⟨975, 904, 3, 8, 100⟩,
  ⟨975, 960, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range975J1Keys : erdos1011PriceS10A4L5Range975J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range975J1Domain 975 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range975J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range975J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range975J1 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 976) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 645 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range975J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range975J1Keys erdos1011PriceS10A4L5Range975J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range975J1
