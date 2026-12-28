import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange747Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange747Table : List Erdos1011PriceWitness := [
  ⟨747, 1, 6, 6, 50⟩,
  ⟨747, 2, 6, 4, 50⟩,
  ⟨747, 8, 6, 2, 48⟩,
  ⟨747, 9, 6, 6, 80⟩,
  ⟨747, 10, 6, 4, 80⟩,
  ⟨747, 32, 6, 4, 50⟩,
  ⟨747, 33, 6, 6, 82⟩,
  ⟨747, 34, 6, 6, 80⟩,
  ⟨747, 40, 6, 4, 80⟩,
  ⟨747, 41, 6, 6, 102⟩,
  ⟨747, 42, 6, 6, 100⟩,
  ⟨747, 64, 6, 6, 50⟩,
  ⟨747, 66, 6, 6, 82⟩,
  ⟨747, 72, 6, 6, 80⟩,
  ⟨747, 74, 6, 6, 102⟩,
  ⟨747, 128, 6, 6, 50⟩,
  ⟨747, 129, 5, 8, 82⟩,
  ⟨747, 130, 6, 6, 82⟩,
  ⟨747, 136, 6, 6, 80⟩,
  ⟨747, 137, 4, 8, 100⟩,
  ⟨747, 138, 6, 6, 102⟩,
  ⟨747, 160, 6, 6, 82⟩,
  ⟨747, 161, 4, 8, 100⟩,
  ⟨747, 162, 5, 8, 102⟩,
  ⟨747, 168, 6, 6, 102⟩,
  ⟨747, 169, 4, 8, 110⟩,
  ⟨747, 170, 5, 8, 112⟩,
  ⟨747, 192, 5, 8, 82⟩,
  ⟨747, 194, 4, 8, 100⟩,
  ⟨747, 200, 4, 8, 100⟩,
  ⟨747, 202, 4, 8, 110⟩,
  ⟨747, 512, 6, 6, 50⟩,
  ⟨747, 513, 5, 8, 82⟩,
  ⟨747, 514, 6, 6, 82⟩,
  ⟨747, 520, 6, 6, 80⟩,
  ⟨747, 521, 4, 8, 100⟩,
  ⟨747, 522, 6, 6, 102⟩,
  ⟨747, 544, 6, 6, 82⟩,
  ⟨747, 545, 4, 8, 100⟩,
  ⟨747, 546, 5, 8, 102⟩,
  ⟨747, 552, 6, 6, 102⟩,
  ⟨747, 553, 4, 8, 110⟩,
  ⟨747, 554, 5, 8, 112⟩,
  ⟨747, 576, 5, 8, 82⟩,
  ⟨747, 578, 4, 8, 100⟩,
  ⟨747, 584, 4, 8, 100⟩,
  ⟨747, 586, 4, 8, 110⟩,
  ⟨747, 640, 4, 8, 82⟩,
  ⟨747, 641, 4, 10, 94⟩,
  ⟨747, 642, 4, 8, 98⟩,
  ⟨747, 648, 4, 8, 98⟩,
  ⟨747, 649, 4, 10, 104⟩,
  ⟨747, 650, 4, 8, 108⟩,
  ⟨747, 672, 4, 8, 98⟩,
  ⟨747, 673, 4, 10, 104⟩,
  ⟨747, 674, 4, 8, 108⟩,
  ⟨747, 680, 4, 8, 108⟩,
  ⟨747, 681, 4, 10, 108⟩,
  ⟨747, 682, 4, 10, 112⟩,
  ⟨747, 704, 4, 10, 94⟩,
  ⟨747, 706, 4, 10, 104⟩,
  ⟨747, 712, 4, 10, 104⟩,
  ⟨747, 714, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange747Keys : erdos1011PriceS10A6L7EdgeRange747Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange747Domain 747 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange747Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange747Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange747 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange747Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange747Keys erdos1011PriceS10A6L7EdgeRange747Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange747
