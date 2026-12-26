import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range893J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (584 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range893J1Table : List Erdos1011PriceWitness := [
  ⟨893, 584, 4, 8, 90⟩,
  ⟨893, 585, 3, 8, 102⟩,
  ⟨893, 592, 4, 8, 90⟩,
  ⟨893, 596, 3, 8, 102⟩,
  ⟨893, 608, 3, 8, 90⟩,
  ⟨893, 609, 3, 8, 100⟩,
  ⟨893, 612, 3, 8, 100⟩,
  ⟨893, 616, 3, 8, 94⟩,
  ⟨893, 624, 3, 8, 94⟩,
  ⟨893, 768, 4, 6, 70⟩,
  ⟨893, 769, 4, 6, 90⟩,
  ⟨893, 772, 4, 6, 90⟩,
  ⟨893, 773, 4, 8, 104⟩,
  ⟨893, 776, 4, 8, 90⟩,
  ⟨893, 777, 3, 8, 102⟩,
  ⟨893, 784, 4, 8, 90⟩,
  ⟨893, 788, 3, 8, 102⟩,
  ⟨893, 800, 3, 8, 90⟩,
  ⟨893, 801, 3, 8, 100⟩,
  ⟨893, 804, 3, 8, 100⟩,
  ⟨893, 808, 3, 8, 94⟩,
  ⟨893, 816, 3, 8, 94⟩,
  ⟨893, 832, 3, 8, 90⟩,
  ⟨893, 833, 3, 8, 100⟩,
  ⟨893, 836, 3, 8, 100⟩,
  ⟨893, 840, 3, 8, 94⟩,
  ⟨893, 848, 3, 8, 94⟩,
  ⟨893, 864, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range893J1Keys : erdos1011PriceS10A4L5Range893J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range893J1Domain 893 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range893J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range893J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range893J1 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 584 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range893J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range893J1Keys erdos1011PriceS10A4L5Range893J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range893J1
