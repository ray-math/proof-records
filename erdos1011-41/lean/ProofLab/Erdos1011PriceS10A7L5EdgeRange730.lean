import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange730Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange730Table : List Erdos1011PriceWitness := [
  ⟨730, 2, 8, 4, 52⟩,
  ⟨730, 8, 8, 6, 54⟩,
  ⟨730, 10, 8, 6, 86⟩,
  ⟨730, 16, 8, 6, 54⟩,
  ⟨730, 18, 8, 6, 86⟩,
  ⟨730, 64, 8, 8, 54⟩,
  ⟨730, 66, 8, 8, 86⟩,
  ⟨730, 72, 8, 8, 88⟩,
  ⟨730, 74, 8, 8, 106⟩,
  ⟨730, 80, 8, 8, 88⟩,
  ⟨730, 82, 8, 8, 106⟩,
  ⟨730, 128, 8, 8, 54⟩,
  ⟨730, 130, 8, 8, 86⟩,
  ⟨730, 136, 8, 8, 88⟩,
  ⟨730, 138, 8, 8, 106⟩,
  ⟨730, 144, 8, 8, 88⟩,
  ⟨730, 146, 8, 8, 106⟩,
  ⟨730, 192, 6, 10, 86⟩,
  ⟨730, 194, 6, 10, 102⟩,
  ⟨730, 200, 6, 10, 102⟩,
  ⟨730, 202, 6, 10, 108⟩,
  ⟨730, 208, 6, 10, 102⟩,
  ⟨730, 210, 6, 10, 108⟩,
  ⟨730, 512, 8, 8, 54⟩,
  ⟨730, 514, 8, 8, 86⟩,
  ⟨730, 520, 8, 8, 88⟩,
  ⟨730, 522, 8, 8, 106⟩,
  ⟨730, 528, 8, 8, 88⟩,
  ⟨730, 530, 8, 8, 106⟩,
  ⟨730, 576, 6, 10, 86⟩,
  ⟨730, 578, 6, 10, 102⟩,
  ⟨730, 584, 6, 10, 102⟩,
  ⟨730, 586, 6, 10, 108⟩,
  ⟨730, 592, 6, 10, 102⟩,
  ⟨730, 594, 6, 10, 108⟩,
  ⟨730, 640, 6, 10, 86⟩,
  ⟨730, 642, 6, 10, 102⟩,
  ⟨730, 648, 6, 10, 102⟩,
  ⟨730, 650, 6, 10, 108⟩,
  ⟨730, 656, 6, 10, 102⟩,
  ⟨730, 658, 6, 10, 108⟩,
  ⟨730, 704, 4, 12, 96⟩,
  ⟨730, 706, 4, 12, 102⟩,
  ⟨730, 712, 4, 12, 96⟩,
  ⟨730, 714, 4, 12, 96⟩,
  ⟨730, 720, 4, 12, 96⟩,
  ⟨730, 722, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange730Keys : erdos1011PriceS10A7L5EdgeRange730Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange730Domain 730 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange730Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange730Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange730 {R J : Nat}
    (hR : 730 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange730Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange730Keys erdos1011PriceS10A7L5EdgeRange730Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange730
