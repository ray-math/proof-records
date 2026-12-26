import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1001Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1001Table : List Erdos1011PriceWitness := [
  ⟨1001, 1, 6, 4, 42⟩,
  ⟨1001, 8, 6, 2, 40⟩,
  ⟨1001, 9, 4, 4, 66⟩,
  ⟨1001, 32, 6, 4, 40⟩,
  ⟨1001, 33, 4, 4, 68⟩,
  ⟨1001, 40, 4, 4, 68⟩,
  ⟨1001, 41, 4, 6, 82⟩,
  ⟨1001, 64, 6, 6, 42⟩,
  ⟨1001, 72, 4, 6, 66⟩,
  ⟨1001, 128, 6, 6, 42⟩,
  ⟨1001, 129, 4, 6, 66⟩,
  ⟨1001, 136, 4, 6, 66⟩,
  ⟨1001, 137, 4, 6, 80⟩,
  ⟨1001, 160, 4, 6, 66⟩,
  ⟨1001, 161, 4, 6, 82⟩,
  ⟨1001, 168, 4, 6, 82⟩,
  ⟨1001, 169, 4, 6, 92⟩,
  ⟨1001, 192, 4, 6, 66⟩,
  ⟨1001, 200, 4, 6, 82⟩,
  ⟨1001, 256, 6, 6, 42⟩,
  ⟨1001, 257, 4, 6, 66⟩,
  ⟨1001, 264, 4, 6, 66⟩,
  ⟨1001, 265, 4, 6, 80⟩,
  ⟨1001, 288, 4, 6, 66⟩,
  ⟨1001, 289, 4, 6, 82⟩,
  ⟨1001, 296, 4, 6, 82⟩,
  ⟨1001, 297, 4, 6, 92⟩,
  ⟨1001, 320, 4, 6, 66⟩,
  ⟨1001, 328, 4, 6, 82⟩,
  ⟨1001, 384, 4, 6, 66⟩,
  ⟨1001, 385, 4, 8, 82⟩,
  ⟨1001, 392, 4, 6, 82⟩,
  ⟨1001, 393, 4, 8, 90⟩,
  ⟨1001, 416, 4, 8, 82⟩,
  ⟨1001, 417, 4, 8, 92⟩,
  ⟨1001, 424, 4, 8, 92⟩,
  ⟨1001, 425, 4, 8, 96⟩,
  ⟨1001, 448, 4, 8, 82⟩,
  ⟨1001, 456, 4, 8, 92⟩,
  ⟨1001, 512, 6, 6, 42⟩,
  ⟨1001, 513, 4, 6, 66⟩,
  ⟨1001, 520, 4, 6, 66⟩,
  ⟨1001, 521, 4, 6, 80⟩,
  ⟨1001, 544, 4, 6, 66⟩,
  ⟨1001, 545, 4, 6, 82⟩,
  ⟨1001, 552, 4, 6, 82⟩,
  ⟨1001, 553, 4, 6, 92⟩,
  ⟨1001, 576, 4, 6, 66⟩,
  ⟨1001, 584, 4, 6, 82⟩,
  ⟨1001, 640, 4, 6, 66⟩,
  ⟨1001, 641, 4, 8, 82⟩,
  ⟨1001, 648, 4, 6, 82⟩,
  ⟨1001, 649, 4, 8, 90⟩,
  ⟨1001, 672, 4, 8, 82⟩,
  ⟨1001, 673, 4, 8, 92⟩,
  ⟨1001, 680, 4, 8, 92⟩,
  ⟨1001, 681, 4, 8, 96⟩,
  ⟨1001, 704, 4, 8, 82⟩,
  ⟨1001, 712, 4, 8, 92⟩,
  ⟨1001, 768, 4, 6, 66⟩,
  ⟨1001, 769, 4, 8, 82⟩,
  ⟨1001, 776, 4, 6, 82⟩,
  ⟨1001, 777, 4, 8, 90⟩,
  ⟨1001, 800, 4, 8, 82⟩,
  ⟨1001, 801, 4, 8, 92⟩,
  ⟨1001, 808, 4, 8, 92⟩,
  ⟨1001, 809, 4, 8, 96⟩,
  ⟨1001, 832, 4, 8, 82⟩,
  ⟨1001, 840, 4, 8, 92⟩,
  ⟨1001, 896, 3, 9, 82⟩,
  ⟨1001, 897, 2, 10, 90⟩,
  ⟨1001, 904, 3, 9, 91⟩,
  ⟨1001, 905, 2, 10, 90⟩,
  ⟨1001, 928, 2, 10, 90⟩,
  ⟨1001, 929, 2, 10, 92⟩,
  ⟨1001, 936, 2, 10, 94⟩,
  ⟨1001, 937, 2, 10, 94⟩,
  ⟨1001, 960, 2, 10, 86⟩,
  ⟨1001, 968, 2, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange1001Keys : erdos1011PriceS10A6L7EdgeRange1001Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1001Domain 1001 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1001Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1001Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1001 {R J : Nat}
    (hR : 1001 ≤ R ∧ R < 1002) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1001Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1001Keys erdos1011PriceS10A6L7EdgeRange1001Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1001
