import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange734Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange734Table : List Erdos1011PriceWitness := [
  ⟨734, 2, 6, 4, 50⟩,
  ⟨734, 4, 6, 6, 50⟩,
  ⟨734, 8, 6, 6, 50⟩,
  ⟨734, 10, 6, 6, 82⟩,
  ⟨734, 16, 6, 4, 50⟩,
  ⟨734, 18, 6, 6, 80⟩,
  ⟨734, 20, 6, 6, 82⟩,
  ⟨734, 64, 6, 2, 48⟩,
  ⟨734, 66, 6, 4, 80⟩,
  ⟨734, 68, 6, 6, 80⟩,
  ⟨734, 72, 6, 6, 80⟩,
  ⟨734, 74, 6, 6, 102⟩,
  ⟨734, 80, 6, 4, 80⟩,
  ⟨734, 82, 6, 6, 100⟩,
  ⟨734, 84, 6, 6, 102⟩,
  ⟨734, 128, 6, 6, 50⟩,
  ⟨734, 130, 6, 6, 82⟩,
  ⟨734, 132, 5, 8, 82⟩,
  ⟨734, 136, 5, 8, 82⟩,
  ⟨734, 138, 4, 8, 100⟩,
  ⟨734, 144, 6, 6, 82⟩,
  ⟨734, 146, 5, 8, 102⟩,
  ⟨734, 148, 4, 8, 100⟩,
  ⟨734, 192, 6, 6, 80⟩,
  ⟨734, 194, 6, 6, 102⟩,
  ⟨734, 196, 4, 8, 100⟩,
  ⟨734, 200, 4, 8, 100⟩,
  ⟨734, 202, 4, 8, 110⟩,
  ⟨734, 208, 6, 6, 102⟩,
  ⟨734, 210, 5, 8, 112⟩,
  ⟨734, 212, 4, 8, 110⟩,
  ⟨734, 512, 6, 6, 50⟩,
  ⟨734, 514, 6, 6, 82⟩,
  ⟨734, 516, 5, 8, 82⟩,
  ⟨734, 520, 5, 8, 82⟩,
  ⟨734, 522, 4, 8, 100⟩,
  ⟨734, 528, 6, 6, 82⟩,
  ⟨734, 530, 5, 8, 102⟩,
  ⟨734, 532, 4, 8, 100⟩,
  ⟨734, 576, 6, 6, 80⟩,
  ⟨734, 578, 6, 6, 102⟩,
  ⟨734, 580, 4, 8, 100⟩,
  ⟨734, 584, 4, 8, 100⟩,
  ⟨734, 586, 4, 8, 110⟩,
  ⟨734, 592, 6, 6, 102⟩,
  ⟨734, 594, 5, 8, 112⟩,
  ⟨734, 596, 4, 8, 110⟩,
  ⟨734, 640, 4, 8, 82⟩,
  ⟨734, 642, 4, 8, 98⟩,
  ⟨734, 644, 4, 10, 94⟩,
  ⟨734, 648, 4, 10, 94⟩,
  ⟨734, 650, 4, 10, 104⟩,
  ⟨734, 656, 4, 8, 98⟩,
  ⟨734, 658, 4, 8, 108⟩,
  ⟨734, 660, 4, 10, 104⟩,
  ⟨734, 704, 4, 8, 98⟩,
  ⟨734, 706, 4, 8, 108⟩,
  ⟨734, 708, 4, 10, 104⟩,
  ⟨734, 712, 4, 10, 104⟩,
  ⟨734, 714, 4, 10, 108⟩,
  ⟨734, 720, 4, 8, 108⟩,
  ⟨734, 722, 4, 10, 112⟩,
  ⟨734, 724, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange734Keys : erdos1011PriceS10A6L7EdgeRange734Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange734Domain 734 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange734Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange734Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange734 {R J : Nat}
    (hR : 734 ≤ R ∧ R < 735) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange734Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange734Keys erdos1011PriceS10A6L7EdgeRange734Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange734
