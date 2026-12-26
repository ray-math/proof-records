import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range351Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range351Table : List Erdos1011PriceWitness := [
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
  ⟨351, 69, 6, 10, 110⟩,
  ⟨351, 72, 6, 8, 88⟩,
  ⟨351, 73, 6, 10, 110⟩,
  ⟨351, 74, 6, 10, 110⟩,
  ⟨351, 80, 6, 8, 88⟩,
  ⟨351, 82, 6, 10, 110⟩,
  ⟨351, 84, 6, 10, 110⟩,
  ⟨351, 256, 6, 6, 56⟩,
  ⟨351, 257, 6, 8, 88⟩,
  ⟨351, 258, 6, 8, 88⟩,
  ⟨351, 260, 6, 8, 88⟩,
  ⟨351, 261, 6, 10, 110⟩,
  ⟨351, 264, 6, 8, 88⟩,
  ⟨351, 265, 6, 10, 110⟩,
  ⟨351, 266, 6, 10, 110⟩,
  ⟨351, 272, 6, 8, 88⟩,
  ⟨351, 274, 6, 10, 110⟩,
  ⟨351, 276, 6, 10, 110⟩,
  ⟨351, 320, 6, 8, 88⟩,
  ⟨351, 321, 6, 10, 110⟩,
  ⟨351, 322, 6, 10, 110⟩,
  ⟨351, 324, 6, 10, 110⟩,
  ⟨351, 325, 5, 10, 118⟩,
  ⟨351, 328, 6, 10, 110⟩,
  ⟨351, 329, 5, 10, 118⟩,
  ⟨351, 330, 5, 10, 118⟩,
  ⟨351, 336, 6, 10, 110⟩,
  ⟨351, 338, 5, 10, 118⟩,
  ⟨351, 340, 5, 10, 118⟩,
  ⟨352, 32, 10, 10, 30⟩,
  ⟨352, 64, 10, 10, 30⟩,
  ⟨352, 96, 10, 10, 40⟩,
  ⟨352, 256, 10, 10, 30⟩,
  ⟨352, 288, 10, 10, 40⟩,
  ⟨352, 320, 10, 10, 40⟩,
  ⟨352, 352, 0, 10, 30⟩,
  ⟨353, 1, 10, 8, 38⟩,
  ⟨353, 32, 10, 10, 40⟩,
  ⟨353, 33, 10, 10, 60⟩,
  ⟨353, 64, 10, 10, 40⟩,
  ⟨353, 65, 10, 10, 60⟩,
  ⟨353, 96, 8, 10, 58⟩,
  ⟨353, 97, 8, 10, 60⟩,
  ⟨353, 256, 10, 10, 40⟩,
  ⟨353, 257, 10, 10, 60⟩,
  ⟨353, 288, 8, 10, 58⟩,
  ⟨353, 289, 8, 10, 60⟩,
  ⟨353, 320, 8, 10, 58⟩,
  ⟨353, 321, 8, 10, 60⟩,
  ⟨353, 352, 6, 10, 52⟩,
  ⟨353, 353, 0, 10, 40⟩,
  ⟨354, 2, 10, 8, 38⟩,
  ⟨354, 32, 10, 10, 40⟩,
  ⟨354, 34, 10, 10, 60⟩,
  ⟨354, 64, 10, 10, 40⟩,
  ⟨354, 66, 10, 10, 60⟩,
  ⟨354, 96, 8, 10, 58⟩,
  ⟨354, 98, 8, 10, 60⟩,
  ⟨354, 256, 10, 10, 40⟩,
  ⟨354, 258, 10, 10, 60⟩,
  ⟨354, 288, 8, 10, 58⟩,
  ⟨354, 290, 8, 10, 60⟩,
  ⟨354, 320, 8, 10, 58⟩,
  ⟨354, 322, 8, 10, 60⟩,
  ⟨354, 352, 6, 10, 52⟩,
  ⟨354, 354, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range351Keys : erdos1011PriceS10A5L5Range351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range351Domain 351 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range351Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range351Keys erdos1011PriceS10A5L5Range351Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range351
