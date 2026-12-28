import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range453Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range453Table : List Erdos1011PriceWitness := [
  ⟨453, 1, 8, 4, 38⟩,
  ⟨453, 4, 8, 4, 38⟩,
  ⟨453, 5, 6, 6, 60⟩,
  ⟨453, 64, 6, 8, 40⟩,
  ⟨453, 65, 6, 8, 60⟩,
  ⟨453, 68, 6, 8, 60⟩,
  ⟨453, 69, 6, 8, 68⟩,
  ⟨453, 128, 6, 8, 40⟩,
  ⟨453, 129, 6, 8, 60⟩,
  ⟨453, 132, 6, 8, 60⟩,
  ⟨453, 133, 6, 8, 68⟩,
  ⟨453, 192, 6, 8, 60⟩,
  ⟨453, 193, 6, 8, 70⟩,
  ⟨453, 196, 6, 8, 70⟩,
  ⟨453, 197, 6, 10, 68⟩,
  ⟨453, 256, 6, 8, 40⟩,
  ⟨453, 257, 6, 8, 60⟩,
  ⟨453, 260, 6, 8, 60⟩,
  ⟨453, 261, 6, 8, 68⟩,
  ⟨453, 320, 6, 8, 60⟩,
  ⟨453, 321, 6, 8, 70⟩,
  ⟨453, 324, 6, 8, 70⟩,
  ⟨453, 325, 6, 10, 68⟩,
  ⟨453, 384, 6, 8, 60⟩,
  ⟨453, 385, 6, 8, 70⟩,
  ⟨453, 388, 6, 8, 70⟩,
  ⟨453, 389, 6, 10, 68⟩,
  ⟨453, 448, 3, 10, 58⟩,
  ⟨453, 449, 0, 10, 56⟩,
  ⟨453, 452, 0, 10, 56⟩,
  ⟨453, 453, 0, 10, 50⟩,
  ⟨454, 2, 6, 6, 36⟩,
  ⟨454, 4, 6, 6, 36⟩,
  ⟨454, 64, 6, 6, 36⟩,
  ⟨454, 66, 6, 8, 56⟩,
  ⟨454, 68, 6, 8, 56⟩,
  ⟨454, 128, 6, 6, 36⟩,
  ⟨454, 130, 6, 8, 56⟩,
  ⟨454, 132, 6, 8, 56⟩,
  ⟨454, 192, 6, 8, 56⟩,
  ⟨454, 194, 6, 8, 68⟩,
  ⟨454, 196, 6, 8, 68⟩,
  ⟨454, 256, 6, 6, 36⟩,
  ⟨454, 258, 6, 8, 56⟩,
  ⟨454, 260, 6, 8, 56⟩,
  ⟨454, 320, 6, 8, 56⟩,
  ⟨454, 322, 6, 8, 68⟩,
  ⟨454, 324, 6, 8, 68⟩,
  ⟨454, 384, 6, 8, 56⟩,
  ⟨454, 386, 6, 8, 68⟩,
  ⟨454, 388, 6, 8, 68⟩,
  ⟨454, 448, 4, 10, 62⟩,
  ⟨454, 450, 4, 10, 60⟩,
  ⟨454, 452, 4, 10, 60⟩]

theorem erdos1011PriceS9A5L5Range453Keys : erdos1011PriceS9A5L5Range453Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range453Domain 453 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range453Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range453Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range453 {R J : Nat}
    (hR : 453 ≤ R ∧ R < 455) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range453Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range453Keys erdos1011PriceS9A5L5Range453Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range453
