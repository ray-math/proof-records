import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range465Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range465Table : List Erdos1011PriceWitness := [
  ⟨465, 1, 6, 6, 34⟩,
  ⟨465, 16, 6, 4, 32⟩,
  ⟨465, 17, 6, 6, 52⟩,
  ⟨465, 64, 6, 4, 34⟩,
  ⟨465, 80, 6, 6, 52⟩,
  ⟨465, 128, 6, 6, 34⟩,
  ⟨465, 129, 4, 8, 54⟩,
  ⟨465, 144, 6, 6, 52⟩,
  ⟨465, 145, 4, 8, 62⟩,
  ⟨465, 192, 6, 6, 54⟩,
  ⟨465, 208, 6, 8, 62⟩,
  ⟨465, 256, 6, 6, 34⟩,
  ⟨465, 257, 4, 8, 54⟩,
  ⟨465, 272, 6, 6, 52⟩,
  ⟨465, 273, 4, 8, 62⟩,
  ⟨465, 320, 6, 6, 54⟩,
  ⟨465, 336, 6, 8, 62⟩,
  ⟨465, 384, 4, 8, 48⟩,
  ⟨465, 385, 3, 8, 56⟩,
  ⟨465, 400, 4, 8, 56⟩,
  ⟨465, 401, 2, 8, 58⟩,
  ⟨465, 448, 4, 8, 56⟩,
  ⟨465, 464, 4, 8, 60⟩,
  ⟨466, 2, 6, 4, 38⟩,
  ⟨466, 16, 6, 4, 38⟩,
  ⟨466, 18, 6, 4, 56⟩,
  ⟨466, 64, 6, 4, 36⟩,
  ⟨466, 66, 6, 4, 56⟩,
  ⟨466, 80, 6, 4, 56⟩,
  ⟨466, 82, 6, 6, 62⟩,
  ⟨466, 128, 6, 8, 36⟩,
  ⟨466, 130, 6, 8, 56⟩,
  ⟨466, 144, 6, 8, 56⟩,
  ⟨466, 146, 6, 8, 64⟩,
  ⟨466, 192, 6, 6, 56⟩,
  ⟨466, 194, 6, 8, 64⟩,
  ⟨466, 208, 6, 8, 64⟩,
  ⟨466, 210, 6, 8, 60⟩,
  ⟨466, 256, 6, 8, 36⟩,
  ⟨466, 258, 6, 8, 56⟩,
  ⟨466, 272, 6, 8, 56⟩,
  ⟨466, 274, 6, 8, 64⟩,
  ⟨466, 320, 6, 6, 56⟩,
  ⟨466, 322, 6, 8, 64⟩,
  ⟨466, 336, 6, 8, 64⟩,
  ⟨466, 338, 6, 8, 60⟩,
  ⟨466, 384, 4, 8, 48⟩,
  ⟨466, 386, 3, 8, 55⟩,
  ⟨466, 400, 3, 8, 55⟩,
  ⟨466, 402, 0, 10, 50⟩,
  ⟨466, 448, 2, 8, 56⟩,
  ⟨466, 450, 0, 10, 56⟩,
  ⟨466, 464, 0, 10, 56⟩,
  ⟨466, 466, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L7Range465Keys : erdos1011PriceS9A5L7Range465Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range465Domain 465 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range465Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range465Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range465 {R J : Nat}
    (hR : 465 ≤ R ∧ R < 467) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range465Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range465Keys erdos1011PriceS9A5L7Range465Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range465
