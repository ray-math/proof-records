import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange717Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange717Table : List Erdos1011PriceWitness := [
  ⟨717, 1, 8, 4, 52⟩,
  ⟨717, 4, 8, 6, 54⟩,
  ⟨717, 5, 8, 6, 86⟩,
  ⟨717, 8, 8, 6, 54⟩,
  ⟨717, 9, 8, 6, 86⟩,
  ⟨717, 64, 8, 8, 54⟩,
  ⟨717, 65, 8, 8, 86⟩,
  ⟨717, 68, 8, 8, 88⟩,
  ⟨717, 69, 8, 8, 106⟩,
  ⟨717, 72, 8, 8, 88⟩,
  ⟨717, 73, 8, 8, 106⟩,
  ⟨717, 128, 8, 8, 54⟩,
  ⟨717, 129, 8, 8, 86⟩,
  ⟨717, 132, 8, 8, 88⟩,
  ⟨717, 133, 8, 8, 106⟩,
  ⟨717, 136, 8, 8, 88⟩,
  ⟨717, 137, 8, 8, 106⟩,
  ⟨717, 192, 6, 10, 86⟩,
  ⟨717, 193, 6, 10, 102⟩,
  ⟨717, 196, 6, 10, 102⟩,
  ⟨717, 197, 6, 10, 108⟩,
  ⟨717, 200, 6, 10, 102⟩,
  ⟨717, 201, 6, 10, 108⟩,
  ⟨717, 512, 8, 8, 54⟩,
  ⟨717, 513, 8, 8, 86⟩,
  ⟨717, 516, 8, 8, 88⟩,
  ⟨717, 517, 8, 8, 106⟩,
  ⟨717, 520, 8, 8, 88⟩,
  ⟨717, 521, 8, 8, 106⟩,
  ⟨717, 576, 6, 10, 86⟩,
  ⟨717, 577, 6, 10, 102⟩,
  ⟨717, 580, 6, 10, 102⟩,
  ⟨717, 581, 6, 10, 108⟩,
  ⟨717, 584, 6, 10, 102⟩,
  ⟨717, 585, 6, 10, 108⟩,
  ⟨717, 640, 6, 10, 86⟩,
  ⟨717, 641, 6, 10, 102⟩,
  ⟨717, 644, 6, 10, 102⟩,
  ⟨717, 645, 6, 10, 108⟩,
  ⟨717, 648, 6, 10, 102⟩,
  ⟨717, 649, 6, 10, 108⟩,
  ⟨717, 704, 4, 12, 96⟩,
  ⟨717, 705, 4, 12, 102⟩,
  ⟨717, 708, 4, 12, 96⟩,
  ⟨717, 709, 4, 12, 96⟩,
  ⟨717, 712, 4, 12, 96⟩,
  ⟨717, 713, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange717Keys : erdos1011PriceS10A7L5EdgeRange717Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange717Domain 717 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange717Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange717Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange717 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 718) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange717Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange717Keys erdos1011PriceS10A7L5EdgeRange717Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange717
