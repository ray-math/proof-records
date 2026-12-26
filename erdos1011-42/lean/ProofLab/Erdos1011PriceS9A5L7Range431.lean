import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range431Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range431Table : List Erdos1011PriceWitness := [
  ⟨431, 1, 4, 2, 36⟩,
  ⟨431, 2, 4, 4, 36⟩,
  ⟨431, 4, 4, 4, 36⟩,
  ⟨431, 5, 4, 4, 58⟩,
  ⟨431, 8, 4, 2, 36⟩,
  ⟨431, 9, 4, 4, 56⟩,
  ⟨431, 10, 4, 4, 58⟩,
  ⟨431, 32, 4, 0, 34⟩,
  ⟨431, 33, 4, 2, 56⟩,
  ⟨431, 34, 4, 4, 56⟩,
  ⟨431, 36, 4, 4, 56⟩,
  ⟨431, 37, 4, 4, 72⟩,
  ⟨431, 40, 4, 2, 56⟩,
  ⟨431, 41, 4, 4, 70⟩,
  ⟨431, 42, 4, 4, 72⟩,
  ⟨431, 128, 4, 4, 36⟩,
  ⟨431, 129, 4, 4, 58⟩,
  ⟨431, 130, 4, 6, 58⟩,
  ⟨431, 132, 4, 6, 58⟩,
  ⟨431, 133, 3, 7, 72⟩,
  ⟨431, 136, 4, 4, 58⟩,
  ⟨431, 137, 4, 6, 72⟩,
  ⟨431, 138, 3, 7, 72⟩,
  ⟨431, 160, 4, 4, 56⟩,
  ⟨431, 161, 4, 4, 72⟩,
  ⟨431, 162, 3, 6, 71⟩,
  ⟨431, 164, 3, 6, 71⟩,
  ⟨431, 165, 3, 7, 80⟩,
  ⟨431, 168, 4, 4, 72⟩,
  ⟨431, 169, 4, 6, 80⟩,
  ⟨431, 170, 3, 7, 80⟩,
  ⟨431, 256, 4, 4, 36⟩,
  ⟨431, 257, 4, 4, 58⟩,
  ⟨431, 258, 4, 6, 58⟩,
  ⟨431, 260, 4, 6, 58⟩,
  ⟨431, 261, 3, 7, 72⟩,
  ⟨431, 264, 4, 4, 58⟩,
  ⟨431, 265, 4, 6, 72⟩,
  ⟨431, 266, 3, 7, 72⟩,
  ⟨431, 288, 4, 4, 56⟩,
  ⟨431, 289, 4, 4, 72⟩,
  ⟨431, 290, 3, 6, 71⟩,
  ⟨431, 292, 3, 6, 71⟩,
  ⟨431, 293, 3, 7, 80⟩,
  ⟨431, 296, 4, 4, 72⟩,
  ⟨431, 297, 4, 6, 80⟩,
  ⟨431, 298, 3, 7, 80⟩,
  ⟨431, 384, 3, 7, 57⟩,
  ⟨431, 385, 2, 8, 68⟩,
  ⟨431, 386, 2, 8, 64⟩,
  ⟨431, 388, 2, 8, 64⟩,
  ⟨431, 389, 2, 8, 72⟩,
  ⟨431, 392, 2, 8, 68⟩,
  ⟨431, 393, 2, 8, 72⟩,
  ⟨431, 394, 2, 8, 72⟩,
  ⟨431, 416, 3, 6, 70⟩,
  ⟨431, 417, 2, 8, 76⟩,
  ⟨431, 418, 2, 8, 72⟩,
  ⟨431, 420, 2, 8, 72⟩,
  ⟨431, 421, 2, 8, 78⟩,
  ⟨431, 424, 2, 8, 76⟩,
  ⟨431, 425, 2, 8, 78⟩,
  ⟨431, 426, 2, 8, 78⟩,
  ⟨432, 16, 6, 6, 28⟩,
  ⟨432, 32, 6, 6, 28⟩,
  ⟨432, 128, 6, 6, 28⟩,
  ⟨432, 144, 6, 8, 42⟩,
  ⟨432, 160, 6, 8, 42⟩,
  ⟨432, 256, 6, 6, 28⟩,
  ⟨432, 272, 6, 8, 42⟩,
  ⟨432, 288, 6, 8, 42⟩,
  ⟨432, 384, 6, 8, 42⟩,
  ⟨432, 400, 4, 10, 48⟩,
  ⟨432, 416, 4, 10, 48⟩]

theorem erdos1011PriceS9A5L7Range431Keys : erdos1011PriceS9A5L7Range431Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range431Domain 431 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range431Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range431Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range431 {R J : Nat}
    (hR : 431 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range431Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range431Keys erdos1011PriceS9A5L7Range431Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range431
