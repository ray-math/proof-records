import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1021J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1021J1Table : List Erdos1011PriceWitness := [
  ⟨1021, 513, 3, 3, 56⟩,
  ⟨1021, 516, 3, 3, 56⟩,
  ⟨1021, 517, 3, 5, 76⟩,
  ⟨1021, 520, 3, 5, 58⟩,
  ⟨1021, 521, 3, 5, 76⟩,
  ⟨1021, 528, 3, 5, 58⟩,
  ⟨1021, 529, 3, 5, 76⟩,
  ⟨1021, 532, 3, 5, 76⟩,
  ⟨1021, 533, 3, 6, 91⟩,
  ⟨1021, 544, 3, 5, 58⟩,
  ⟨1021, 545, 3, 5, 76⟩,
  ⟨1021, 548, 3, 5, 76⟩,
  ⟨1021, 549, 3, 6, 91⟩,
  ⟨1021, 552, 3, 6, 78⟩,
  ⟨1021, 553, 3, 6, 92⟩,
  ⟨1021, 576, 3, 5, 58⟩,
  ⟨1021, 580, 3, 5, 76⟩,
  ⟨1021, 584, 2, 6, 78⟩,
  ⟨1021, 592, 3, 6, 78⟩,
  ⟨1021, 596, 3, 6, 92⟩,
  ⟨1021, 640, 3, 5, 58⟩,
  ⟨1021, 641, 3, 5, 76⟩,
  ⟨1021, 644, 3, 5, 76⟩,
  ⟨1021, 645, 3, 6, 91⟩,
  ⟨1021, 648, 2, 6, 74⟩,
  ⟨1021, 649, 2, 6, 86⟩,
  ⟨1021, 656, 2, 6, 78⟩,
  ⟨1021, 657, 2, 6, 90⟩,
  ⟨1021, 660, 2, 6, 90⟩,
  ⟨1021, 672, 2, 6, 78⟩,
  ⟨1021, 673, 2, 6, 90⟩,
  ⟨1021, 676, 2, 6, 90⟩,
  ⟨1021, 680, 2, 8, 86⟩,
  ⟨1021, 704, 2, 6, 74⟩,
  ⟨1021, 708, 2, 6, 86⟩,
  ⟨1021, 712, 2, 8, 82⟩,
  ⟨1021, 720, 2, 8, 86⟩,
  ⟨1021, 768, 3, 5, 58⟩,
  ⟨1021, 769, 3, 5, 76⟩,
  ⟨1021, 772, 3, 5, 76⟩,
  ⟨1021, 773, 3, 6, 91⟩,
  ⟨1021, 776, 2, 6, 74⟩,
  ⟨1021, 777, 2, 6, 86⟩,
  ⟨1021, 784, 2, 6, 78⟩,
  ⟨1021, 785, 2, 6, 90⟩,
  ⟨1021, 788, 2, 6, 90⟩,
  ⟨1021, 800, 2, 6, 78⟩,
  ⟨1021, 801, 2, 6, 90⟩,
  ⟨1021, 804, 2, 6, 90⟩,
  ⟨1021, 808, 2, 8, 86⟩,
  ⟨1021, 832, 2, 6, 74⟩,
  ⟨1021, 836, 2, 6, 86⟩,
  ⟨1021, 840, 2, 8, 82⟩,
  ⟨1021, 848, 2, 8, 86⟩,
  ⟨1021, 896, 2, 6, 70⟩,
  ⟨1021, 897, 2, 6, 82⟩,
  ⟨1021, 900, 2, 6, 82⟩,
  ⟨1021, 904, 2, 8, 80⟩,
  ⟨1021, 912, 2, 8, 82⟩,
  ⟨1021, 928, 2, 8, 82⟩,
  ⟨1021, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range1021J1Keys : erdos1011PriceS10A4L7Range1021J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1021J1Domain 1021 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1021J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1021J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1021J1 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1021J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1021J1Keys erdos1011PriceS10A4L7Range1021J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1021J1
