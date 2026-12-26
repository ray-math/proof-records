import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange985Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange985Table : List Erdos1011PriceWitness := [
  ⟨985, 1, 6, 4, 42⟩,
  ⟨985, 8, 6, 4, 42⟩,
  ⟨985, 9, 4, 6, 64⟩,
  ⟨985, 16, 6, 4, 40⟩,
  ⟨985, 17, 4, 4, 66⟩,
  ⟨985, 64, 6, 4, 40⟩,
  ⟨985, 72, 4, 4, 66⟩,
  ⟨985, 80, 4, 4, 68⟩,
  ⟨985, 128, 4, 6, 42⟩,
  ⟨985, 129, 4, 6, 64⟩,
  ⟨985, 136, 4, 6, 64⟩,
  ⟨985, 137, 4, 6, 80⟩,
  ⟨985, 144, 4, 6, 64⟩,
  ⟨985, 145, 4, 6, 80⟩,
  ⟨985, 192, 4, 6, 64⟩,
  ⟨985, 200, 4, 6, 80⟩,
  ⟨985, 208, 4, 6, 82⟩,
  ⟨985, 256, 4, 6, 42⟩,
  ⟨985, 257, 4, 6, 64⟩,
  ⟨985, 264, 4, 6, 64⟩,
  ⟨985, 265, 4, 6, 80⟩,
  ⟨985, 272, 4, 6, 64⟩,
  ⟨985, 273, 4, 6, 80⟩,
  ⟨985, 320, 4, 6, 64⟩,
  ⟨985, 328, 4, 6, 80⟩,
  ⟨985, 336, 4, 6, 82⟩,
  ⟨985, 384, 4, 6, 64⟩,
  ⟨985, 385, 4, 8, 80⟩,
  ⟨985, 392, 4, 8, 80⟩,
  ⟨985, 393, 3, 9, 88⟩,
  ⟨985, 400, 4, 8, 80⟩,
  ⟨985, 401, 4, 8, 90⟩,
  ⟨985, 448, 4, 8, 80⟩,
  ⟨985, 456, 4, 8, 90⟩,
  ⟨985, 464, 4, 8, 92⟩,
  ⟨985, 512, 4, 6, 42⟩,
  ⟨985, 513, 4, 6, 64⟩,
  ⟨985, 520, 4, 6, 64⟩,
  ⟨985, 521, 4, 6, 80⟩,
  ⟨985, 528, 4, 6, 64⟩,
  ⟨985, 529, 4, 6, 80⟩,
  ⟨985, 576, 4, 6, 64⟩,
  ⟨985, 584, 4, 6, 80⟩,
  ⟨985, 592, 4, 6, 82⟩,
  ⟨985, 640, 4, 6, 64⟩,
  ⟨985, 641, 4, 8, 80⟩,
  ⟨985, 648, 4, 8, 80⟩,
  ⟨985, 649, 3, 9, 88⟩,
  ⟨985, 656, 4, 8, 80⟩,
  ⟨985, 657, 4, 8, 90⟩,
  ⟨985, 704, 4, 8, 80⟩,
  ⟨985, 712, 4, 8, 90⟩,
  ⟨985, 720, 4, 8, 92⟩,
  ⟨985, 768, 4, 6, 64⟩,
  ⟨985, 769, 4, 8, 80⟩,
  ⟨985, 776, 4, 8, 80⟩,
  ⟨985, 777, 3, 9, 88⟩,
  ⟨985, 784, 4, 8, 80⟩,
  ⟨985, 785, 4, 8, 90⟩,
  ⟨985, 832, 4, 8, 80⟩,
  ⟨985, 840, 4, 8, 90⟩,
  ⟨985, 848, 4, 8, 92⟩,
  ⟨985, 896, 3, 9, 79⟩,
  ⟨985, 897, 3, 10, 87⟩,
  ⟨985, 904, 3, 10, 87⟩,
  ⟨985, 905, 2, 10, 88⟩,
  ⟨985, 912, 2, 10, 88⟩,
  ⟨985, 913, 2, 10, 88⟩,
  ⟨985, 960, 2, 10, 88⟩,
  ⟨985, 968, 2, 10, 88⟩,
  ⟨985, 976, 2, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange985Keys : erdos1011PriceS10A6L7EdgeRange985Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange985Domain 985 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange985Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange985Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange985 {R J : Nat}
    (hR : 985 ≤ R ∧ R < 986) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange985Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange985Keys erdos1011PriceS10A6L7EdgeRange985Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange985
