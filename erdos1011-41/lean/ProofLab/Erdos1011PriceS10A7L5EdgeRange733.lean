import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange733Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange733Table : List Erdos1011PriceWitness := [
  ⟨733, 1, 6, 4, 52⟩,
  ⟨733, 4, 6, 4, 52⟩,
  ⟨733, 5, 6, 6, 84⟩,
  ⟨733, 8, 6, 6, 52⟩,
  ⟨733, 9, 6, 6, 84⟩,
  ⟨733, 16, 6, 6, 52⟩,
  ⟨733, 20, 6, 6, 84⟩,
  ⟨733, 64, 6, 6, 52⟩,
  ⟨733, 65, 6, 6, 84⟩,
  ⟨733, 68, 6, 6, 84⟩,
  ⟨733, 69, 6, 8, 106⟩,
  ⟨733, 72, 6, 8, 84⟩,
  ⟨733, 73, 6, 8, 106⟩,
  ⟨733, 80, 6, 8, 84⟩,
  ⟨733, 84, 6, 8, 106⟩,
  ⟨733, 128, 6, 6, 52⟩,
  ⟨733, 129, 6, 6, 84⟩,
  ⟨733, 132, 6, 6, 84⟩,
  ⟨733, 133, 6, 8, 106⟩,
  ⟨733, 136, 6, 8, 84⟩,
  ⟨733, 137, 6, 8, 106⟩,
  ⟨733, 144, 6, 8, 84⟩,
  ⟨733, 148, 6, 8, 106⟩,
  ⟨733, 192, 6, 8, 84⟩,
  ⟨733, 193, 6, 8, 106⟩,
  ⟨733, 196, 6, 8, 106⟩,
  ⟨733, 197, 5, 10, 120⟩,
  ⟨733, 200, 4, 10, 106⟩,
  ⟨733, 201, 4, 10, 116⟩,
  ⟨733, 208, 4, 10, 106⟩,
  ⟨733, 212, 4, 10, 116⟩,
  ⟨733, 512, 6, 6, 52⟩,
  ⟨733, 513, 6, 6, 84⟩,
  ⟨733, 516, 6, 6, 84⟩,
  ⟨733, 517, 6, 8, 106⟩,
  ⟨733, 520, 6, 8, 84⟩,
  ⟨733, 521, 6, 8, 106⟩,
  ⟨733, 528, 6, 8, 84⟩,
  ⟨733, 532, 6, 8, 106⟩,
  ⟨733, 576, 6, 8, 84⟩,
  ⟨733, 577, 6, 8, 106⟩,
  ⟨733, 580, 6, 8, 106⟩,
  ⟨733, 581, 5, 10, 120⟩,
  ⟨733, 584, 4, 10, 106⟩,
  ⟨733, 585, 4, 10, 116⟩,
  ⟨733, 592, 4, 10, 106⟩,
  ⟨733, 596, 4, 10, 116⟩,
  ⟨733, 640, 6, 8, 84⟩,
  ⟨733, 641, 6, 8, 106⟩,
  ⟨733, 644, 6, 8, 106⟩,
  ⟨733, 645, 5, 10, 120⟩,
  ⟨733, 648, 4, 10, 106⟩,
  ⟨733, 649, 4, 10, 116⟩,
  ⟨733, 656, 4, 10, 106⟩,
  ⟨733, 660, 4, 10, 116⟩,
  ⟨733, 704, 4, 10, 104⟩,
  ⟨733, 705, 4, 10, 114⟩,
  ⟨733, 708, 4, 10, 114⟩,
  ⟨733, 709, 4, 12, 122⟩,
  ⟨733, 712, 4, 12, 112⟩,
  ⟨733, 713, 4, 12, 116⟩,
  ⟨733, 720, 4, 12, 112⟩,
  ⟨733, 724, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange733Keys : erdos1011PriceS10A7L5EdgeRange733Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange733Domain 733 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange733Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange733Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange733 {R J : Nat}
    (hR : 733 ≤ R ∧ R < 734) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange733Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange733Keys erdos1011PriceS10A7L5EdgeRange733Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange733
