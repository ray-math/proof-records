import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange727Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange727Table : List Erdos1011PriceWitness := [
  ⟨727, 1, 6, 6, 50⟩,
  ⟨727, 2, 6, 6, 50⟩,
  ⟨727, 4, 6, 4, 50⟩,
  ⟨727, 5, 6, 6, 82⟩,
  ⟨727, 16, 6, 2, 48⟩,
  ⟨727, 17, 6, 6, 80⟩,
  ⟨727, 18, 6, 6, 80⟩,
  ⟨727, 20, 6, 4, 80⟩,
  ⟨727, 21, 6, 6, 102⟩,
  ⟨727, 64, 6, 4, 50⟩,
  ⟨727, 66, 6, 6, 82⟩,
  ⟨727, 68, 6, 6, 80⟩,
  ⟨727, 80, 6, 4, 80⟩,
  ⟨727, 82, 6, 6, 102⟩,
  ⟨727, 84, 6, 6, 100⟩,
  ⟨727, 128, 6, 6, 50⟩,
  ⟨727, 129, 5, 8, 82⟩,
  ⟨727, 130, 5, 8, 82⟩,
  ⟨727, 132, 6, 6, 82⟩,
  ⟨727, 133, 4, 8, 100⟩,
  ⟨727, 144, 6, 6, 80⟩,
  ⟨727, 145, 4, 8, 100⟩,
  ⟨727, 146, 4, 8, 100⟩,
  ⟨727, 148, 6, 6, 102⟩,
  ⟨727, 149, 4, 8, 110⟩,
  ⟨727, 192, 6, 6, 82⟩,
  ⟨727, 194, 4, 8, 100⟩,
  ⟨727, 196, 5, 8, 102⟩,
  ⟨727, 208, 6, 6, 102⟩,
  ⟨727, 210, 4, 8, 110⟩,
  ⟨727, 212, 5, 8, 112⟩,
  ⟨727, 512, 6, 6, 50⟩,
  ⟨727, 513, 5, 8, 82⟩,
  ⟨727, 514, 5, 8, 82⟩,
  ⟨727, 516, 6, 6, 82⟩,
  ⟨727, 517, 4, 8, 100⟩,
  ⟨727, 528, 6, 6, 80⟩,
  ⟨727, 529, 4, 8, 100⟩,
  ⟨727, 530, 4, 8, 100⟩,
  ⟨727, 532, 6, 6, 102⟩,
  ⟨727, 533, 4, 8, 110⟩,
  ⟨727, 576, 6, 6, 82⟩,
  ⟨727, 578, 4, 8, 100⟩,
  ⟨727, 580, 5, 8, 102⟩,
  ⟨727, 592, 6, 6, 102⟩,
  ⟨727, 594, 4, 8, 110⟩,
  ⟨727, 596, 5, 8, 112⟩,
  ⟨727, 640, 4, 8, 82⟩,
  ⟨727, 641, 4, 10, 94⟩,
  ⟨727, 642, 4, 10, 94⟩,
  ⟨727, 644, 4, 8, 98⟩,
  ⟨727, 645, 4, 10, 104⟩,
  ⟨727, 656, 4, 8, 98⟩,
  ⟨727, 657, 4, 10, 104⟩,
  ⟨727, 658, 4, 10, 104⟩,
  ⟨727, 660, 4, 8, 108⟩,
  ⟨727, 661, 4, 10, 108⟩,
  ⟨727, 704, 4, 8, 98⟩,
  ⟨727, 706, 4, 10, 104⟩,
  ⟨727, 708, 4, 8, 108⟩,
  ⟨727, 720, 4, 8, 108⟩,
  ⟨727, 722, 4, 10, 108⟩,
  ⟨727, 724, 4, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange727Keys : erdos1011PriceS10A6L7EdgeRange727Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange727Domain 727 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange727Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange727Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange727 {R J : Nat}
    (hR : 727 ≤ R ∧ R < 728) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange727Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange727Keys erdos1011PriceS10A6L7EdgeRange727Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange727
