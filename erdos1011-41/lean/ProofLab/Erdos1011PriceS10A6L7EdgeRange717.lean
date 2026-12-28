import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange717Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange717Table : List Erdos1011PriceWitness := [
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
  ⟨717, 133, 6, 8, 90⟩,
  ⟨717, 136, 6, 8, 72⟩,
  ⟨717, 137, 6, 8, 88⟩,
  ⟨717, 192, 6, 8, 72⟩,
  ⟨717, 196, 6, 8, 88⟩,
  ⟨717, 200, 6, 8, 88⟩,
  ⟨717, 512, 6, 8, 46⟩,
  ⟨717, 513, 6, 8, 72⟩,
  ⟨717, 516, 6, 8, 72⟩,
  ⟨717, 517, 6, 8, 90⟩,
  ⟨717, 520, 6, 8, 72⟩,
  ⟨717, 521, 6, 8, 88⟩,
  ⟨717, 576, 6, 8, 72⟩,
  ⟨717, 580, 6, 8, 88⟩,
  ⟨717, 584, 6, 8, 88⟩,
  ⟨717, 640, 6, 8, 72⟩,
  ⟨717, 641, 6, 10, 88⟩,
  ⟨717, 644, 6, 10, 88⟩,
  ⟨717, 645, 4, 10, 96⟩,
  ⟨717, 648, 4, 10, 86⟩,
  ⟨717, 649, 4, 10, 90⟩,
  ⟨717, 704, 4, 10, 86⟩,
  ⟨717, 708, 4, 10, 90⟩,
  ⟨717, 712, 4, 10, 86⟩,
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
  ⟨718, 132, 6, 8, 74⟩,
  ⟨718, 136, 6, 8, 74⟩,
  ⟨718, 138, 6, 8, 90⟩,
  ⟨718, 192, 6, 8, 74⟩,
  ⟨718, 194, 6, 8, 90⟩,
  ⟨718, 196, 6, 8, 90⟩,
  ⟨718, 200, 6, 8, 88⟩,
  ⟨718, 202, 6, 8, 96⟩,
  ⟨718, 512, 6, 8, 48⟩,
  ⟨718, 514, 6, 8, 74⟩,
  ⟨718, 516, 6, 8, 74⟩,
  ⟨718, 520, 6, 8, 74⟩,
  ⟨718, 522, 6, 8, 90⟩,
  ⟨718, 576, 6, 8, 74⟩,
  ⟨718, 578, 6, 8, 90⟩,
  ⟨718, 580, 6, 8, 90⟩,
  ⟨718, 584, 6, 8, 88⟩,
  ⟨718, 586, 6, 8, 96⟩,
  ⟨718, 640, 6, 8, 74⟩,
  ⟨718, 642, 6, 10, 90⟩,
  ⟨718, 644, 4, 10, 86⟩,
  ⟨718, 648, 6, 10, 90⟩,
  ⟨718, 650, 4, 10, 96⟩,
  ⟨718, 704, 6, 8, 90⟩,
  ⟨718, 706, 6, 10, 96⟩,
  ⟨718, 708, 4, 10, 92⟩,
  ⟨718, 712, 6, 10, 94⟩,
  ⟨718, 714, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange717Keys : erdos1011PriceS10A6L7EdgeRange717Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange717Domain 717 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange717Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange717Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange717 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 719) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange717Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange717Keys erdos1011PriceS10A6L7EdgeRange717Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange717
