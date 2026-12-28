import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range465Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range465Table : List Erdos1011PriceWitness := [
  ⟨465, 1, 6, 6, 36⟩,
  ⟨465, 16, 6, 6, 36⟩,
  ⟨465, 64, 6, 6, 36⟩,
  ⟨465, 65, 6, 8, 56⟩,
  ⟨465, 80, 6, 8, 56⟩,
  ⟨465, 128, 6, 6, 36⟩,
  ⟨465, 129, 6, 8, 56⟩,
  ⟨465, 144, 6, 8, 56⟩,
  ⟨465, 192, 6, 8, 56⟩,
  ⟨465, 193, 6, 8, 68⟩,
  ⟨465, 208, 6, 8, 68⟩,
  ⟨465, 256, 6, 6, 36⟩,
  ⟨465, 257, 6, 8, 56⟩,
  ⟨465, 272, 6, 8, 56⟩,
  ⟨465, 320, 6, 8, 56⟩,
  ⟨465, 321, 6, 8, 68⟩,
  ⟨465, 336, 6, 8, 68⟩,
  ⟨465, 384, 6, 8, 56⟩,
  ⟨465, 385, 6, 8, 68⟩,
  ⟨465, 400, 6, 8, 68⟩,
  ⟨465, 448, 4, 10, 62⟩,
  ⟨465, 449, 4, 10, 60⟩,
  ⟨465, 464, 4, 10, 60⟩,
  ⟨466, 2, 8, 4, 38⟩,
  ⟨466, 16, 8, 4, 38⟩,
  ⟨466, 18, 6, 6, 60⟩,
  ⟨466, 64, 6, 8, 40⟩,
  ⟨466, 66, 6, 8, 60⟩,
  ⟨466, 80, 6, 8, 60⟩,
  ⟨466, 82, 6, 8, 68⟩,
  ⟨466, 128, 6, 8, 40⟩,
  ⟨466, 130, 6, 8, 60⟩,
  ⟨466, 144, 6, 8, 60⟩,
  ⟨466, 146, 6, 8, 68⟩,
  ⟨466, 192, 6, 8, 60⟩,
  ⟨466, 194, 6, 8, 70⟩,
  ⟨466, 208, 6, 8, 70⟩,
  ⟨466, 210, 6, 10, 68⟩,
  ⟨466, 256, 6, 8, 40⟩,
  ⟨466, 258, 6, 8, 60⟩,
  ⟨466, 272, 6, 8, 60⟩,
  ⟨466, 274, 6, 8, 68⟩,
  ⟨466, 320, 6, 8, 60⟩,
  ⟨466, 322, 6, 8, 70⟩,
  ⟨466, 336, 6, 8, 70⟩,
  ⟨466, 338, 6, 10, 68⟩,
  ⟨466, 384, 6, 8, 60⟩,
  ⟨466, 386, 6, 8, 70⟩,
  ⟨466, 400, 6, 8, 70⟩,
  ⟨466, 402, 6, 10, 68⟩,
  ⟨466, 448, 3, 10, 58⟩,
  ⟨466, 450, 0, 10, 56⟩,
  ⟨466, 464, 0, 10, 56⟩,
  ⟨466, 466, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range465Keys : erdos1011PriceS9A5L5Range465Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range465Domain 465 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range465Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range465Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range465 {R J : Nat}
    (hR : 465 ≤ R ∧ R < 467) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range465Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range465Keys erdos1011PriceS9A5L5Range465Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range465
