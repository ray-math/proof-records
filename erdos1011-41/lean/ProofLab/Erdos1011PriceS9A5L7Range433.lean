import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range433Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 6, 4, 32⟩,
  ⟨433, 16, 6, 6, 34⟩,
  ⟨433, 17, 6, 6, 52⟩,
  ⟨433, 32, 6, 4, 34⟩,
  ⟨433, 33, 6, 6, 52⟩,
  ⟨433, 128, 6, 6, 34⟩,
  ⟨433, 129, 6, 6, 52⟩,
  ⟨433, 144, 4, 8, 54⟩,
  ⟨433, 145, 4, 8, 62⟩,
  ⟨433, 160, 6, 6, 54⟩,
  ⟨433, 161, 6, 8, 62⟩,
  ⟨433, 256, 6, 6, 34⟩,
  ⟨433, 257, 6, 6, 52⟩,
  ⟨433, 272, 4, 8, 54⟩,
  ⟨433, 273, 4, 8, 62⟩,
  ⟨433, 288, 6, 6, 54⟩,
  ⟨433, 289, 6, 8, 62⟩,
  ⟨433, 384, 4, 8, 48⟩,
  ⟨433, 385, 4, 8, 56⟩,
  ⟨433, 400, 3, 8, 56⟩,
  ⟨433, 401, 2, 8, 58⟩,
  ⟨433, 416, 4, 8, 56⟩,
  ⟨433, 417, 4, 8, 60⟩,
  ⟨434, 2, 6, 4, 30⟩,
  ⟨434, 16, 6, 6, 30⟩,
  ⟨434, 18, 6, 6, 48⟩,
  ⟨434, 32, 6, 6, 30⟩,
  ⟨434, 34, 6, 6, 48⟩,
  ⟨434, 128, 6, 6, 30⟩,
  ⟨434, 130, 6, 6, 50⟩,
  ⟨434, 144, 6, 6, 52⟩,
  ⟨434, 146, 4, 8, 60⟩,
  ⟨434, 160, 6, 6, 52⟩,
  ⟨434, 162, 4, 8, 60⟩,
  ⟨434, 256, 6, 6, 30⟩,
  ⟨434, 258, 6, 6, 50⟩,
  ⟨434, 272, 6, 6, 52⟩,
  ⟨434, 274, 4, 8, 60⟩,
  ⟨434, 288, 6, 6, 52⟩,
  ⟨434, 290, 4, 8, 60⟩,
  ⟨434, 384, 4, 8, 50⟩,
  ⟨434, 386, 4, 8, 58⟩,
  ⟨434, 400, 4, 8, 58⟩,
  ⟨434, 402, 4, 8, 60⟩,
  ⟨434, 416, 4, 8, 58⟩,
  ⟨434, 418, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range433Keys : erdos1011PriceS9A5L7Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range433Domain 433 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 435) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range433Keys erdos1011PriceS9A5L7Range433Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range433
