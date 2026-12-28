import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange392Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange392Table : List Erdos1011PriceWitness := [
  ⟨392, 8, 10, 10, 42⟩,
  ⟨392, 128, 10, 12, 38⟩,
  ⟨392, 136, 10, 12, 50⟩,
  ⟨392, 256, 10, 12, 38⟩,
  ⟨392, 264, 10, 12, 50⟩,
  ⟨392, 384, 8, 14, 48⟩,
  ⟨392, 392, 0, 14, 42⟩,
  ⟨393, 1, 10, 8, 48⟩,
  ⟨393, 8, 10, 8, 48⟩,
  ⟨393, 9, 10, 10, 68⟩,
  ⟨393, 128, 10, 12, 46⟩,
  ⟨393, 129, 10, 12, 68⟩,
  ⟨393, 136, 10, 12, 68⟩,
  ⟨393, 137, 10, 12, 70⟩,
  ⟨393, 256, 10, 12, 46⟩,
  ⟨393, 257, 10, 12, 68⟩,
  ⟨393, 264, 10, 12, 68⟩,
  ⟨393, 265, 10, 12, 70⟩,
  ⟨393, 384, 8, 12, 64⟩,
  ⟨393, 385, 8, 12, 68⟩,
  ⟨393, 392, 8, 12, 68⟩,
  ⟨393, 393, 0, 14, 56⟩,
  ⟨394, 2, 10, 8, 48⟩,
  ⟨394, 8, 10, 8, 48⟩,
  ⟨394, 10, 10, 10, 68⟩,
  ⟨394, 128, 10, 12, 46⟩,
  ⟨394, 130, 10, 12, 68⟩,
  ⟨394, 136, 10, 12, 68⟩,
  ⟨394, 138, 10, 12, 70⟩,
  ⟨394, 256, 10, 12, 46⟩,
  ⟨394, 258, 10, 12, 68⟩,
  ⟨394, 264, 10, 12, 68⟩,
  ⟨394, 266, 10, 12, 70⟩,
  ⟨394, 384, 8, 12, 64⟩,
  ⟨394, 386, 8, 12, 68⟩,
  ⟨394, 392, 8, 12, 68⟩,
  ⟨394, 394, 0, 14, 56⟩,
  ⟨395, 1, 10, 8, 54⟩,
  ⟨395, 2, 10, 8, 54⟩,
  ⟨395, 8, 10, 6, 52⟩,
  ⟨395, 9, 10, 8, 84⟩,
  ⟨395, 10, 10, 8, 84⟩,
  ⟨395, 128, 10, 10, 54⟩,
  ⟨395, 129, 10, 10, 86⟩,
  ⟨395, 130, 10, 10, 86⟩,
  ⟨395, 136, 10, 10, 84⟩,
  ⟨395, 137, 10, 10, 98⟩,
  ⟨395, 138, 10, 10, 98⟩,
  ⟨395, 256, 10, 10, 54⟩,
  ⟨395, 257, 10, 10, 86⟩,
  ⟨395, 258, 10, 10, 86⟩,
  ⟨395, 264, 10, 10, 84⟩,
  ⟨395, 265, 10, 10, 98⟩,
  ⟨395, 266, 10, 10, 98⟩,
  ⟨395, 384, 8, 12, 78⟩,
  ⟨395, 385, 6, 12, 90⟩,
  ⟨395, 386, 6, 12, 90⟩,
  ⟨395, 392, 8, 12, 90⟩,
  ⟨395, 393, 8, 12, 88⟩,
  ⟨395, 394, 8, 12, 88⟩,
  ⟨396, 4, 10, 10, 44⟩,
  ⟨396, 8, 10, 10, 44⟩,
  ⟨396, 128, 10, 10, 44⟩,
  ⟨396, 132, 10, 12, 66⟩,
  ⟨396, 136, 10, 12, 66⟩,
  ⟨396, 256, 10, 10, 44⟩,
  ⟨396, 260, 10, 12, 66⟩,
  ⟨396, 264, 10, 12, 66⟩,
  ⟨396, 384, 8, 12, 66⟩,
  ⟨396, 388, 8, 12, 70⟩,
  ⟨396, 392, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange392Keys : erdos1011PriceS10A7L5EdgeRange392Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange392Domain 392 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange392Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange392Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange392 {R J : Nat}
    (hR : 392 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange392Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange392Keys erdos1011PriceS10A7L5EdgeRange392Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange392
