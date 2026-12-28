import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange762Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange762Table : List Erdos1011PriceWitness := [
  ⟨762, 2, 6, 2, 48⟩,
  ⟨762, 8, 6, 4, 50⟩,
  ⟨762, 10, 6, 4, 80⟩,
  ⟨762, 16, 6, 6, 50⟩,
  ⟨762, 18, 6, 6, 80⟩,
  ⟨762, 32, 6, 6, 50⟩,
  ⟨762, 34, 6, 6, 80⟩,
  ⟨762, 40, 6, 6, 82⟩,
  ⟨762, 42, 6, 6, 102⟩,
  ⟨762, 64, 6, 4, 50⟩,
  ⟨762, 66, 6, 4, 80⟩,
  ⟨762, 72, 6, 6, 80⟩,
  ⟨762, 74, 6, 6, 100⟩,
  ⟨762, 80, 6, 6, 82⟩,
  ⟨762, 82, 6, 6, 102⟩,
  ⟨762, 128, 6, 6, 50⟩,
  ⟨762, 130, 6, 6, 80⟩,
  ⟨762, 136, 6, 6, 82⟩,
  ⟨762, 138, 6, 6, 102⟩,
  ⟨762, 144, 5, 8, 82⟩,
  ⟨762, 146, 4, 8, 100⟩,
  ⟨762, 160, 5, 8, 82⟩,
  ⟨762, 162, 4, 8, 100⟩,
  ⟨762, 168, 4, 8, 100⟩,
  ⟨762, 170, 4, 8, 110⟩,
  ⟨762, 192, 6, 6, 82⟩,
  ⟨762, 194, 6, 6, 102⟩,
  ⟨762, 200, 5, 8, 102⟩,
  ⟨762, 202, 5, 8, 112⟩,
  ⟨762, 208, 4, 8, 100⟩,
  ⟨762, 210, 4, 8, 110⟩,
  ⟨762, 512, 6, 6, 50⟩,
  ⟨762, 514, 6, 6, 80⟩,
  ⟨762, 520, 6, 6, 82⟩,
  ⟨762, 522, 6, 6, 102⟩,
  ⟨762, 528, 5, 8, 82⟩,
  ⟨762, 530, 4, 8, 100⟩,
  ⟨762, 544, 5, 8, 82⟩,
  ⟨762, 546, 4, 8, 100⟩,
  ⟨762, 552, 4, 8, 100⟩,
  ⟨762, 554, 4, 8, 110⟩,
  ⟨762, 576, 6, 6, 82⟩,
  ⟨762, 578, 6, 6, 102⟩,
  ⟨762, 584, 5, 8, 102⟩,
  ⟨762, 586, 5, 8, 112⟩,
  ⟨762, 592, 4, 8, 100⟩,
  ⟨762, 594, 4, 8, 110⟩,
  ⟨762, 640, 4, 8, 82⟩,
  ⟨762, 642, 4, 8, 98⟩,
  ⟨762, 648, 4, 8, 98⟩,
  ⟨762, 650, 4, 8, 108⟩,
  ⟨762, 656, 4, 10, 94⟩,
  ⟨762, 658, 4, 10, 104⟩,
  ⟨762, 672, 4, 10, 94⟩,
  ⟨762, 674, 4, 10, 104⟩,
  ⟨762, 680, 4, 10, 104⟩,
  ⟨762, 682, 4, 10, 108⟩,
  ⟨762, 704, 4, 8, 98⟩,
  ⟨762, 706, 4, 8, 108⟩,
  ⟨762, 712, 4, 8, 108⟩,
  ⟨762, 714, 4, 10, 112⟩,
  ⟨762, 720, 4, 10, 104⟩,
  ⟨762, 722, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange762Keys : erdos1011PriceS10A6L7EdgeRange762Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange762Domain 762 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange762Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange762Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange762 {R J : Nat}
    (hR : 762 ≤ R ∧ R < 763) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange762Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange762Keys erdos1011PriceS10A6L7EdgeRange762Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange762
