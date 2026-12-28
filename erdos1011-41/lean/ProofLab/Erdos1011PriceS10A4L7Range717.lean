import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range717Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range717Table : List Erdos1011PriceWitness := [
  ⟨717, 1, 8, 6, 46⟩,
  ⟨717, 4, 8, 6, 46⟩,
  ⟨717, 5, 6, 6, 76⟩,
  ⟨717, 8, 6, 6, 48⟩,
  ⟨717, 9, 6, 6, 74⟩,
  ⟨717, 64, 6, 6, 48⟩,
  ⟨717, 68, 6, 6, 74⟩,
  ⟨717, 72, 6, 8, 72⟩,
  ⟨717, 128, 6, 8, 46⟩,
  ⟨717, 129, 6, 8, 72⟩,
  ⟨717, 132, 6, 8, 72⟩,
  ⟨717, 133, 6, 8, 86⟩,
  ⟨717, 136, 6, 8, 70⟩,
  ⟨717, 137, 6, 8, 84⟩,
  ⟨717, 192, 6, 8, 70⟩,
  ⟨717, 196, 6, 8, 84⟩,
  ⟨717, 200, 6, 8, 82⟩,
  ⟨717, 512, 6, 8, 46⟩,
  ⟨717, 513, 6, 8, 72⟩,
  ⟨717, 516, 6, 8, 72⟩,
  ⟨717, 517, 6, 8, 86⟩,
  ⟨717, 520, 6, 8, 70⟩,
  ⟨717, 521, 6, 8, 84⟩,
  ⟨717, 576, 6, 8, 70⟩,
  ⟨717, 580, 6, 8, 84⟩,
  ⟨717, 584, 6, 8, 82⟩,
  ⟨717, 640, 6, 8, 68⟩,
  ⟨717, 641, 6, 8, 82⟩,
  ⟨717, 644, 6, 8, 82⟩,
  ⟨717, 645, 4, 8, 84⟩,
  ⟨717, 648, 4, 8, 78⟩,
  ⟨717, 649, 4, 8, 78⟩,
  ⟨717, 704, 4, 8, 78⟩,
  ⟨717, 708, 4, 8, 78⟩,
  ⟨717, 712, 4, 8, 72⟩,
  ⟨718, 2, 8, 6, 46⟩,
  ⟨718, 4, 6, 8, 48⟩,
  ⟨718, 8, 8, 6, 48⟩,
  ⟨718, 10, 6, 6, 76⟩,
  ⟨718, 64, 8, 4, 46⟩,
  ⟨718, 66, 6, 6, 76⟩,
  ⟨718, 68, 6, 8, 74⟩,
  ⟨718, 72, 6, 6, 74⟩,
  ⟨718, 74, 6, 8, 90⟩,
  ⟨718, 128, 6, 8, 48⟩,
  ⟨718, 130, 6, 8, 74⟩,
  ⟨718, 132, 6, 8, 70⟩,
  ⟨718, 136, 6, 8, 72⟩,
  ⟨718, 138, 6, 8, 86⟩,
  ⟨718, 192, 6, 8, 74⟩,
  ⟨718, 194, 6, 8, 88⟩,
  ⟨718, 196, 6, 8, 84⟩,
  ⟨718, 200, 6, 8, 86⟩,
  ⟨718, 202, 6, 8, 88⟩,
  ⟨718, 512, 6, 8, 48⟩,
  ⟨718, 514, 6, 8, 74⟩,
  ⟨718, 516, 6, 8, 70⟩,
  ⟨718, 520, 6, 8, 72⟩,
  ⟨718, 522, 6, 8, 86⟩,
  ⟨718, 576, 6, 8, 74⟩,
  ⟨718, 578, 6, 8, 88⟩,
  ⟨718, 580, 6, 8, 84⟩,
  ⟨718, 584, 6, 8, 86⟩,
  ⟨718, 586, 6, 8, 88⟩,
  ⟨718, 640, 6, 8, 70⟩,
  ⟨718, 642, 6, 8, 84⟩,
  ⟨718, 644, 4, 8, 76⟩,
  ⟨718, 648, 6, 8, 82⟩,
  ⟨718, 650, 4, 8, 84⟩,
  ⟨718, 704, 6, 8, 84⟩,
  ⟨718, 706, 6, 8, 86⟩,
  ⟨718, 708, 4, 8, 78⟩,
  ⟨718, 712, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range717Keys : erdos1011PriceS10A4L7Range717Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range717Domain 717 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range717Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range717Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range717 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 719) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range717Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range717Keys erdos1011PriceS10A4L7Range717Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range717
