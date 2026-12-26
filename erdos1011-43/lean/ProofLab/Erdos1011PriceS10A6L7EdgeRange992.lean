import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange992Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange992Table : List Erdos1011PriceWitness := [
  ⟨992, 32, 6, 6, 36⟩,
  ⟨992, 64, 6, 6, 36⟩,
  ⟨992, 128, 6, 6, 36⟩,
  ⟨992, 160, 6, 8, 56⟩,
  ⟨992, 192, 6, 8, 56⟩,
  ⟨992, 256, 6, 6, 36⟩,
  ⟨992, 288, 6, 8, 56⟩,
  ⟨992, 320, 6, 8, 56⟩,
  ⟨992, 384, 6, 8, 56⟩,
  ⟨992, 416, 6, 10, 68⟩,
  ⟨992, 448, 6, 10, 68⟩,
  ⟨992, 512, 6, 6, 36⟩,
  ⟨992, 544, 6, 8, 56⟩,
  ⟨992, 576, 6, 8, 56⟩,
  ⟨992, 640, 6, 8, 56⟩,
  ⟨992, 672, 6, 10, 68⟩,
  ⟨992, 704, 6, 10, 68⟩,
  ⟨992, 768, 6, 8, 56⟩,
  ⟨992, 800, 6, 10, 68⟩,
  ⟨992, 832, 6, 10, 68⟩,
  ⟨992, 896, 4, 10, 68⟩,
  ⟨992, 928, 4, 10, 70⟩,
  ⟨992, 960, 4, 10, 70⟩,
  ⟨993, 1, 6, 4, 36⟩,
  ⟨993, 32, 6, 4, 36⟩,
  ⟨993, 33, 6, 6, 60⟩,
  ⟨993, 64, 6, 6, 36⟩,
  ⟨993, 128, 6, 6, 36⟩,
  ⟨993, 129, 6, 6, 62⟩,
  ⟨993, 160, 6, 6, 62⟩,
  ⟨993, 161, 4, 8, 78⟩,
  ⟨993, 192, 4, 8, 64⟩,
  ⟨993, 256, 6, 6, 36⟩,
  ⟨993, 257, 6, 6, 62⟩,
  ⟨993, 288, 6, 6, 62⟩,
  ⟨993, 289, 4, 8, 78⟩,
  ⟨993, 320, 4, 8, 64⟩,
  ⟨993, 384, 4, 8, 64⟩,
  ⟨993, 385, 4, 8, 76⟩,
  ⟨993, 416, 4, 8, 76⟩,
  ⟨993, 417, 4, 8, 84⟩,
  ⟨993, 448, 4, 8, 76⟩,
  ⟨993, 512, 6, 6, 36⟩,
  ⟨993, 513, 6, 6, 62⟩,
  ⟨993, 544, 6, 6, 62⟩,
  ⟨993, 545, 4, 8, 78⟩,
  ⟨993, 576, 4, 8, 64⟩,
  ⟨993, 640, 4, 8, 64⟩,
  ⟨993, 641, 4, 8, 76⟩,
  ⟨993, 672, 4, 8, 76⟩,
  ⟨993, 673, 4, 8, 84⟩,
  ⟨993, 704, 4, 8, 76⟩,
  ⟨993, 768, 4, 8, 64⟩,
  ⟨993, 769, 4, 8, 76⟩,
  ⟨993, 800, 4, 8, 76⟩,
  ⟨993, 801, 4, 8, 84⟩,
  ⟨993, 832, 4, 8, 76⟩,
  ⟨993, 896, 4, 8, 76⟩,
  ⟨993, 897, 4, 10, 82⟩,
  ⟨993, 928, 4, 10, 82⟩,
  ⟨993, 929, 4, 10, 84⟩,
  ⟨993, 960, 3, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange992Keys : erdos1011PriceS10A6L7EdgeRange992Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange992Domain 992 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange992Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange992Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange992 {R J : Nat}
    (hR : 992 ≤ R ∧ R < 994) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange992Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange992Keys erdos1011PriceS10A6L7EdgeRange992Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange992
