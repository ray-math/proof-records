import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange973Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange973Table : List Erdos1011PriceWitness := [
  ⟨973, 1, 6, 4, 40⟩,
  ⟨973, 4, 6, 4, 40⟩,
  ⟨973, 5, 4, 4, 68⟩,
  ⟨973, 8, 6, 4, 42⟩,
  ⟨973, 9, 4, 4, 66⟩,
  ⟨973, 64, 6, 4, 42⟩,
  ⟨973, 68, 4, 4, 66⟩,
  ⟨973, 72, 4, 6, 64⟩,
  ⟨973, 128, 4, 6, 42⟩,
  ⟨973, 129, 4, 6, 64⟩,
  ⟨973, 132, 4, 6, 64⟩,
  ⟨973, 133, 4, 6, 82⟩,
  ⟨973, 136, 4, 6, 64⟩,
  ⟨973, 137, 4, 6, 80⟩,
  ⟨973, 192, 4, 6, 64⟩,
  ⟨973, 196, 4, 6, 80⟩,
  ⟨973, 200, 4, 6, 80⟩,
  ⟨973, 256, 4, 6, 42⟩,
  ⟨973, 257, 4, 6, 64⟩,
  ⟨973, 260, 4, 6, 64⟩,
  ⟨973, 261, 4, 6, 82⟩,
  ⟨973, 264, 4, 6, 64⟩,
  ⟨973, 265, 4, 6, 80⟩,
  ⟨973, 320, 4, 6, 64⟩,
  ⟨973, 324, 4, 6, 80⟩,
  ⟨973, 328, 4, 6, 80⟩,
  ⟨973, 384, 4, 6, 64⟩,
  ⟨973, 385, 4, 8, 80⟩,
  ⟨973, 388, 4, 8, 80⟩,
  ⟨973, 389, 4, 8, 92⟩,
  ⟨973, 392, 4, 8, 80⟩,
  ⟨973, 393, 4, 8, 90⟩,
  ⟨973, 448, 4, 8, 80⟩,
  ⟨973, 452, 4, 8, 90⟩,
  ⟨973, 456, 3, 9, 88⟩,
  ⟨973, 512, 4, 6, 42⟩,
  ⟨973, 513, 4, 6, 64⟩,
  ⟨973, 516, 4, 6, 64⟩,
  ⟨973, 517, 4, 6, 82⟩,
  ⟨973, 520, 4, 6, 64⟩,
  ⟨973, 521, 4, 6, 80⟩,
  ⟨973, 576, 4, 6, 64⟩,
  ⟨973, 580, 4, 6, 80⟩,
  ⟨973, 584, 4, 6, 80⟩,
  ⟨973, 640, 4, 6, 64⟩,
  ⟨973, 641, 4, 8, 80⟩,
  ⟨973, 644, 4, 8, 80⟩,
  ⟨973, 645, 4, 8, 92⟩,
  ⟨973, 648, 4, 8, 80⟩,
  ⟨973, 649, 4, 8, 90⟩,
  ⟨973, 704, 4, 8, 80⟩,
  ⟨973, 708, 4, 8, 90⟩,
  ⟨973, 712, 3, 9, 88⟩,
  ⟨973, 768, 4, 6, 64⟩,
  ⟨973, 769, 4, 8, 80⟩,
  ⟨973, 772, 4, 8, 80⟩,
  ⟨973, 773, 4, 8, 92⟩,
  ⟨973, 776, 4, 8, 80⟩,
  ⟨973, 777, 4, 8, 90⟩,
  ⟨973, 832, 4, 8, 80⟩,
  ⟨973, 836, 4, 8, 90⟩,
  ⟨973, 840, 3, 9, 88⟩,
  ⟨973, 896, 3, 9, 79⟩,
  ⟨973, 897, 2, 10, 88⟩,
  ⟨973, 900, 2, 10, 88⟩,
  ⟨973, 901, 2, 10, 92⟩,
  ⟨973, 904, 3, 10, 87⟩,
  ⟨973, 905, 2, 10, 88⟩,
  ⟨973, 960, 3, 10, 87⟩,
  ⟨973, 964, 2, 10, 88⟩,
  ⟨973, 968, 2, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange973Keys : erdos1011PriceS10A6L7EdgeRange973Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange973Domain 973 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange973Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange973Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange973 {R J : Nat}
    (hR : 973 ≤ R ∧ R < 974) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange973Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange973Keys erdos1011PriceS10A6L7EdgeRange973Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange973
