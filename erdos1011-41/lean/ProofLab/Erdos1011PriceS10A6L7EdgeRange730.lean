import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange730Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange730Table : List Erdos1011PriceWitness := [
  ⟨730, 2, 8, 4, 50⟩,
  ⟨730, 8, 8, 6, 52⟩,
  ⟨730, 10, 8, 6, 84⟩,
  ⟨730, 16, 8, 6, 52⟩,
  ⟨730, 18, 8, 6, 82⟩,
  ⟨730, 64, 8, 4, 50⟩,
  ⟨730, 66, 8, 6, 80⟩,
  ⟨730, 72, 8, 6, 82⟩,
  ⟨730, 74, 8, 6, 100⟩,
  ⟨730, 80, 8, 6, 84⟩,
  ⟨730, 82, 8, 6, 100⟩,
  ⟨730, 128, 8, 8, 52⟩,
  ⟨730, 130, 6, 8, 82⟩,
  ⟨730, 136, 6, 8, 82⟩,
  ⟨730, 138, 6, 8, 98⟩,
  ⟨730, 144, 6, 8, 82⟩,
  ⟨730, 146, 6, 8, 96⟩,
  ⟨730, 192, 6, 8, 82⟩,
  ⟨730, 194, 6, 8, 96⟩,
  ⟨730, 200, 6, 8, 96⟩,
  ⟨730, 202, 6, 8, 102⟩,
  ⟨730, 208, 6, 8, 98⟩,
  ⟨730, 210, 6, 8, 102⟩,
  ⟨730, 512, 8, 8, 52⟩,
  ⟨730, 514, 6, 8, 82⟩,
  ⟨730, 520, 6, 8, 82⟩,
  ⟨730, 522, 6, 8, 98⟩,
  ⟨730, 528, 6, 8, 82⟩,
  ⟨730, 530, 6, 8, 96⟩,
  ⟨730, 576, 6, 8, 82⟩,
  ⟨730, 578, 6, 8, 96⟩,
  ⟨730, 584, 6, 8, 96⟩,
  ⟨730, 586, 6, 8, 102⟩,
  ⟨730, 592, 6, 8, 98⟩,
  ⟨730, 594, 6, 8, 102⟩,
  ⟨730, 640, 6, 10, 74⟩,
  ⟨730, 642, 4, 10, 90⟩,
  ⟨730, 648, 4, 10, 84⟩,
  ⟨730, 650, 4, 10, 90⟩,
  ⟨730, 656, 4, 10, 84⟩,
  ⟨730, 658, 4, 10, 88⟩,
  ⟨730, 704, 4, 10, 90⟩,
  ⟨730, 706, 4, 10, 94⟩,
  ⟨730, 712, 4, 10, 88⟩,
  ⟨730, 714, 4, 10, 88⟩,
  ⟨730, 720, 4, 10, 90⟩,
  ⟨730, 722, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange730Keys : erdos1011PriceS10A6L7EdgeRange730Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange730Domain 730 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange730Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange730Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange730 {R J : Nat}
    (hR : 730 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange730Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange730Keys erdos1011PriceS10A6L7EdgeRange730Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange730
