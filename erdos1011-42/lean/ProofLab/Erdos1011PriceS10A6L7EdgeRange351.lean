import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange351Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 6, 6, 52⟩,
  ⟨351, 2, 6, 6, 52⟩,
  ⟨351, 4, 6, 6, 52⟩,
  ⟨351, 5, 6, 8, 84⟩,
  ⟨351, 8, 6, 6, 52⟩,
  ⟨351, 9, 6, 8, 84⟩,
  ⟨351, 10, 6, 8, 84⟩,
  ⟨351, 16, 6, 4, 52⟩,
  ⟨351, 17, 6, 6, 84⟩,
  ⟨351, 18, 6, 6, 84⟩,
  ⟨351, 20, 6, 6, 84⟩,
  ⟨351, 21, 6, 8, 106⟩,
  ⟨351, 64, 6, 4, 52⟩,
  ⟨351, 66, 6, 6, 84⟩,
  ⟨351, 68, 6, 6, 84⟩,
  ⟨351, 72, 6, 6, 84⟩,
  ⟨351, 74, 6, 8, 106⟩,
  ⟨351, 80, 6, 6, 84⟩,
  ⟨351, 82, 6, 8, 106⟩,
  ⟨351, 84, 6, 8, 106⟩,
  ⟨351, 256, 6, 6, 52⟩,
  ⟨351, 257, 6, 8, 84⟩,
  ⟨351, 258, 6, 8, 84⟩,
  ⟨351, 260, 6, 8, 84⟩,
  ⟨351, 261, 4, 10, 106⟩,
  ⟨351, 264, 6, 8, 84⟩,
  ⟨351, 265, 4, 10, 104⟩,
  ⟨351, 266, 4, 10, 106⟩,
  ⟨351, 272, 6, 6, 84⟩,
  ⟨351, 273, 6, 8, 106⟩,
  ⟨351, 274, 6, 8, 106⟩,
  ⟨351, 276, 6, 8, 106⟩,
  ⟨351, 277, 4, 10, 116⟩,
  ⟨351, 320, 6, 6, 84⟩,
  ⟨351, 322, 6, 8, 106⟩,
  ⟨351, 324, 6, 8, 106⟩,
  ⟨351, 328, 6, 8, 106⟩,
  ⟨351, 330, 4, 10, 116⟩,
  ⟨351, 336, 6, 8, 106⟩,
  ⟨351, 338, 5, 10, 120⟩,
  ⟨351, 340, 5, 10, 120⟩,
  ⟨352, 32, 10, 10, 32⟩,
  ⟨352, 64, 10, 10, 32⟩,
  ⟨352, 256, 10, 10, 32⟩,
  ⟨352, 288, 10, 12, 44⟩,
  ⟨352, 320, 10, 12, 44⟩,
  ⟨353, 1, 10, 8, 40⟩,
  ⟨353, 32, 10, 8, 40⟩,
  ⟨353, 33, 10, 10, 60⟩,
  ⟨353, 64, 10, 10, 40⟩,
  ⟨353, 256, 10, 10, 40⟩,
  ⟨353, 257, 8, 10, 62⟩,
  ⟨353, 288, 8, 10, 62⟩,
  ⟨353, 289, 8, 12, 66⟩,
  ⟨353, 320, 8, 12, 60⟩,
  ⟨354, 2, 10, 8, 40⟩,
  ⟨354, 32, 10, 10, 42⟩,
  ⟨354, 34, 10, 10, 62⟩,
  ⟨354, 64, 10, 8, 42⟩,
  ⟨354, 66, 10, 10, 62⟩,
  ⟨354, 256, 8, 10, 42⟩,
  ⟨354, 258, 8, 10, 60⟩,
  ⟨354, 288, 8, 12, 58⟩,
  ⟨354, 290, 8, 12, 62⟩,
  ⟨354, 320, 8, 10, 60⟩,
  ⟨354, 322, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange351Keys : erdos1011PriceS10A6L7EdgeRange351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange351Domain 351 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange351Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange351Keys erdos1011PriceS10A6L7EdgeRange351Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange351
