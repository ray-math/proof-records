import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range361Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range361Table : List Erdos1011PriceWitness := [
  ⟨361, 1, 8, 4, 38⟩,
  ⟨361, 8, 8, 4, 38⟩,
  ⟨361, 9, 6, 6, 60⟩,
  ⟨361, 32, 6, 8, 40⟩,
  ⟨361, 33, 6, 8, 60⟩,
  ⟨361, 40, 6, 8, 60⟩,
  ⟨361, 41, 6, 8, 68⟩,
  ⟨361, 64, 6, 8, 40⟩,
  ⟨361, 65, 6, 8, 60⟩,
  ⟨361, 72, 6, 8, 60⟩,
  ⟨361, 73, 6, 8, 68⟩,
  ⟨361, 96, 6, 8, 60⟩,
  ⟨361, 97, 6, 8, 70⟩,
  ⟨361, 104, 6, 8, 70⟩,
  ⟨361, 105, 6, 10, 68⟩,
  ⟨361, 256, 6, 8, 40⟩,
  ⟨361, 257, 6, 8, 60⟩,
  ⟨361, 264, 6, 8, 60⟩,
  ⟨361, 265, 6, 8, 68⟩,
  ⟨361, 288, 6, 8, 60⟩,
  ⟨361, 289, 6, 8, 70⟩,
  ⟨361, 296, 6, 8, 70⟩,
  ⟨361, 297, 6, 10, 68⟩,
  ⟨361, 320, 6, 8, 60⟩,
  ⟨361, 321, 6, 8, 70⟩,
  ⟨361, 328, 6, 8, 70⟩,
  ⟨361, 329, 6, 10, 68⟩,
  ⟨361, 352, 3, 10, 58⟩,
  ⟨361, 353, 0, 10, 56⟩,
  ⟨361, 360, 0, 10, 56⟩,
  ⟨361, 361, 0, 10, 50⟩,
  ⟨362, 2, 8, 4, 38⟩,
  ⟨362, 8, 8, 4, 38⟩,
  ⟨362, 10, 6, 6, 60⟩,
  ⟨362, 32, 6, 8, 40⟩,
  ⟨362, 34, 6, 8, 60⟩,
  ⟨362, 40, 6, 8, 60⟩,
  ⟨362, 42, 6, 8, 68⟩,
  ⟨362, 64, 6, 8, 40⟩,
  ⟨362, 66, 6, 8, 60⟩,
  ⟨362, 72, 6, 8, 60⟩,
  ⟨362, 74, 6, 8, 68⟩,
  ⟨362, 96, 6, 8, 60⟩,
  ⟨362, 98, 6, 8, 70⟩,
  ⟨362, 104, 6, 8, 70⟩,
  ⟨362, 106, 6, 10, 68⟩,
  ⟨362, 256, 6, 8, 40⟩,
  ⟨362, 258, 6, 8, 60⟩,
  ⟨362, 264, 6, 8, 60⟩,
  ⟨362, 266, 6, 8, 68⟩,
  ⟨362, 288, 6, 8, 60⟩,
  ⟨362, 290, 6, 8, 70⟩,
  ⟨362, 296, 6, 8, 70⟩,
  ⟨362, 298, 6, 10, 68⟩,
  ⟨362, 320, 6, 8, 60⟩,
  ⟨362, 322, 6, 8, 70⟩,
  ⟨362, 328, 6, 8, 70⟩,
  ⟨362, 330, 6, 10, 68⟩,
  ⟨362, 352, 3, 10, 58⟩,
  ⟨362, 354, 0, 10, 56⟩,
  ⟨362, 360, 0, 10, 56⟩,
  ⟨362, 362, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range361Keys : erdos1011PriceS9A5L5Range361Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range361Domain 361 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range361Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range361Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range361 {R J : Nat}
    (hR : 361 ≤ R ∧ R < 363) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range361Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range361Keys erdos1011PriceS9A5L5Range361Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range361
