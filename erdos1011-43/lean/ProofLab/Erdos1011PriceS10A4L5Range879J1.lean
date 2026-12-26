import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range879J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (581 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range879J1Table : List Erdos1011PriceWitness := [
  ⟨879, 581, 3, 8, 102⟩,
  ⟨879, 584, 4, 6, 90⟩,
  ⟨879, 585, 4, 8, 104⟩,
  ⟨879, 586, 3, 8, 102⟩,
  ⟨879, 608, 3, 8, 90⟩,
  ⟨879, 609, 3, 8, 100⟩,
  ⟨879, 610, 3, 8, 94⟩,
  ⟨879, 612, 3, 8, 94⟩,
  ⟨879, 616, 3, 8, 100⟩,
  ⟨879, 768, 4, 6, 70⟩,
  ⟨879, 769, 4, 6, 90⟩,
  ⟨879, 770, 4, 8, 90⟩,
  ⟨879, 772, 4, 8, 90⟩,
  ⟨879, 773, 3, 8, 102⟩,
  ⟨879, 776, 4, 6, 90⟩,
  ⟨879, 777, 4, 8, 104⟩,
  ⟨879, 778, 3, 8, 102⟩,
  ⟨879, 800, 3, 8, 90⟩,
  ⟨879, 801, 3, 8, 100⟩,
  ⟨879, 802, 3, 8, 94⟩,
  ⟨879, 804, 3, 8, 94⟩,
  ⟨879, 808, 3, 8, 100⟩,
  ⟨879, 832, 3, 8, 90⟩,
  ⟨879, 833, 3, 8, 100⟩,
  ⟨879, 834, 3, 8, 94⟩,
  ⟨879, 836, 3, 8, 94⟩,
  ⟨879, 840, 3, 8, 100⟩,
  ⟨879, 864, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range879J1Keys : erdos1011PriceS10A4L5Range879J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range879J1Domain 879 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range879J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range879J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range879J1 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 880) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 581 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range879J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range879J1Keys erdos1011PriceS10A4L5Range879J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range879J1
