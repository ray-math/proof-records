import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange351Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 6, 6, 56⟩,
  ⟨351, 2, 6, 6, 56⟩,
  ⟨351, 4, 6, 6, 56⟩,
  ⟨351, 5, 6, 8, 88⟩,
  ⟨351, 8, 6, 6, 56⟩,
  ⟨351, 9, 6, 8, 88⟩,
  ⟨351, 10, 6, 8, 88⟩,
  ⟨351, 16, 6, 6, 56⟩,
  ⟨351, 18, 6, 8, 88⟩,
  ⟨351, 20, 6, 8, 88⟩,
  ⟨351, 64, 6, 6, 56⟩,
  ⟨351, 65, 6, 8, 88⟩,
  ⟨351, 66, 6, 8, 88⟩,
  ⟨351, 68, 6, 8, 88⟩,
  ⟨351, 69, 6, 10, 112⟩,
  ⟨351, 72, 6, 8, 88⟩,
  ⟨351, 73, 6, 10, 112⟩,
  ⟨351, 74, 6, 10, 112⟩,
  ⟨351, 80, 6, 8, 88⟩,
  ⟨351, 82, 6, 10, 112⟩,
  ⟨351, 84, 6, 10, 112⟩,
  ⟨351, 256, 6, 6, 56⟩,
  ⟨351, 257, 6, 8, 88⟩,
  ⟨351, 258, 6, 8, 88⟩,
  ⟨351, 260, 6, 8, 88⟩,
  ⟨351, 261, 6, 10, 112⟩,
  ⟨351, 264, 6, 8, 88⟩,
  ⟨351, 265, 6, 10, 112⟩,
  ⟨351, 266, 6, 10, 112⟩,
  ⟨351, 272, 6, 8, 88⟩,
  ⟨351, 274, 6, 10, 112⟩,
  ⟨351, 276, 6, 10, 112⟩,
  ⟨351, 320, 6, 8, 88⟩,
  ⟨351, 321, 6, 10, 112⟩,
  ⟨351, 322, 6, 10, 112⟩,
  ⟨351, 324, 6, 10, 112⟩,
  ⟨351, 325, 5, 12, 128⟩,
  ⟨351, 328, 6, 10, 112⟩,
  ⟨351, 329, 5, 12, 128⟩,
  ⟨351, 330, 5, 12, 128⟩,
  ⟨351, 336, 6, 10, 112⟩,
  ⟨351, 338, 5, 12, 128⟩,
  ⟨351, 340, 5, 12, 128⟩,
  ⟨352, 32, 10, 10, 30⟩,
  ⟨352, 64, 10, 10, 30⟩,
  ⟨352, 96, 10, 12, 44⟩,
  ⟨352, 256, 10, 10, 30⟩,
  ⟨352, 288, 10, 12, 44⟩,
  ⟨352, 320, 10, 12, 44⟩,
  ⟨352, 352, 0, 14, 42⟩,
  ⟨353, 1, 10, 8, 38⟩,
  ⟨353, 32, 10, 10, 40⟩,
  ⟨353, 33, 10, 10, 60⟩,
  ⟨353, 64, 10, 10, 40⟩,
  ⟨353, 65, 10, 10, 60⟩,
  ⟨353, 96, 8, 12, 62⟩,
  ⟨353, 97, 8, 12, 66⟩,
  ⟨353, 256, 10, 10, 40⟩,
  ⟨353, 257, 10, 10, 60⟩,
  ⟨353, 288, 8, 12, 62⟩,
  ⟨353, 289, 8, 12, 66⟩,
  ⟨353, 320, 8, 12, 62⟩,
  ⟨353, 321, 8, 12, 66⟩,
  ⟨353, 352, 6, 12, 64⟩,
  ⟨353, 353, 0, 14, 56⟩,
  ⟨354, 2, 10, 8, 38⟩,
  ⟨354, 32, 10, 10, 40⟩,
  ⟨354, 34, 10, 10, 60⟩,
  ⟨354, 64, 10, 10, 40⟩,
  ⟨354, 66, 10, 10, 60⟩,
  ⟨354, 96, 8, 12, 62⟩,
  ⟨354, 98, 8, 12, 66⟩,
  ⟨354, 256, 10, 10, 40⟩,
  ⟨354, 258, 10, 10, 60⟩,
  ⟨354, 288, 8, 12, 62⟩,
  ⟨354, 290, 8, 12, 66⟩,
  ⟨354, 320, 8, 12, 62⟩,
  ⟨354, 322, 8, 12, 66⟩,
  ⟨354, 352, 6, 12, 64⟩,
  ⟨354, 354, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange351Keys : erdos1011PriceS10A7L5EdgeRange351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange351Domain 351 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange351Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange351Keys erdos1011PriceS10A7L5EdgeRange351Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange351
