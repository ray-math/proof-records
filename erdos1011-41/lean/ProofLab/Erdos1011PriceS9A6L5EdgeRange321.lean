import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange321Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange321Table : List Erdos1011PriceWitness := [
  ⟨321, 1, 10, 8, 28⟩,
  ⟨321, 64, 10, 10, 30⟩,
  ⟨321, 65, 10, 10, 40⟩,
  ⟨321, 256, 10, 10, 30⟩,
  ⟨321, 257, 10, 10, 40⟩,
  ⟨321, 320, 6, 12, 40⟩,
  ⟨321, 321, 0, 12, 36⟩,
  ⟨322, 2, 10, 8, 28⟩,
  ⟨322, 64, 10, 10, 30⟩,
  ⟨322, 66, 10, 10, 40⟩,
  ⟨322, 256, 10, 10, 30⟩,
  ⟨322, 258, 10, 10, 40⟩,
  ⟨322, 320, 6, 12, 40⟩,
  ⟨322, 322, 0, 12, 36⟩,
  ⟨323, 1, 8, 8, 36⟩,
  ⟨323, 2, 8, 8, 36⟩,
  ⟨323, 64, 8, 8, 36⟩,
  ⟨323, 65, 8, 10, 54⟩,
  ⟨323, 66, 8, 10, 54⟩,
  ⟨323, 256, 8, 8, 36⟩,
  ⟨323, 257, 8, 10, 54⟩,
  ⟨323, 258, 8, 10, 54⟩,
  ⟨323, 320, 6, 10, 54⟩,
  ⟨323, 321, 6, 10, 58⟩,
  ⟨323, 322, 6, 10, 58⟩,
  ⟨324, 4, 10, 8, 28⟩,
  ⟨324, 64, 10, 10, 30⟩,
  ⟨324, 68, 10, 10, 40⟩,
  ⟨324, 256, 10, 10, 30⟩,
  ⟨324, 260, 10, 10, 40⟩,
  ⟨324, 320, 6, 12, 40⟩,
  ⟨324, 324, 0, 12, 36⟩,
  ⟨325, 1, 10, 6, 38⟩,
  ⟨325, 4, 10, 6, 38⟩,
  ⟨325, 5, 8, 8, 56⟩,
  ⟨325, 64, 8, 10, 38⟩,
  ⟨325, 65, 8, 10, 56⟩,
  ⟨325, 68, 8, 10, 56⟩,
  ⟨325, 69, 8, 10, 58⟩,
  ⟨325, 256, 8, 10, 38⟩,
  ⟨325, 257, 8, 10, 56⟩,
  ⟨325, 260, 8, 10, 56⟩,
  ⟨325, 261, 8, 10, 58⟩,
  ⟨325, 320, 6, 10, 52⟩,
  ⟨325, 321, 6, 10, 56⟩,
  ⟨325, 324, 6, 10, 56⟩,
  ⟨325, 325, 0, 12, 48⟩,
  ⟨326, 2, 8, 8, 36⟩,
  ⟨326, 4, 8, 8, 36⟩,
  ⟨326, 64, 8, 8, 36⟩,
  ⟨326, 66, 8, 10, 54⟩,
  ⟨326, 68, 8, 10, 54⟩,
  ⟨326, 256, 8, 8, 36⟩,
  ⟨326, 258, 8, 10, 54⟩,
  ⟨326, 260, 8, 10, 54⟩,
  ⟨326, 320, 6, 10, 54⟩,
  ⟨326, 322, 6, 10, 58⟩,
  ⟨326, 324, 6, 10, 58⟩,
  ⟨327, 1, 8, 6, 40⟩,
  ⟨327, 2, 8, 8, 40⟩,
  ⟨327, 4, 8, 6, 40⟩,
  ⟨327, 5, 6, 8, 64⟩,
  ⟨327, 64, 8, 8, 40⟩,
  ⟨327, 65, 6, 8, 64⟩,
  ⟨327, 66, 6, 8, 64⟩,
  ⟨327, 68, 6, 8, 64⟩,
  ⟨327, 69, 6, 8, 74⟩,
  ⟨327, 256, 8, 8, 40⟩,
  ⟨327, 257, 6, 8, 64⟩,
  ⟨327, 258, 6, 8, 64⟩,
  ⟨327, 260, 6, 8, 64⟩,
  ⟨327, 261, 6, 8, 74⟩,
  ⟨327, 320, 6, 8, 64⟩,
  ⟨327, 321, 6, 10, 74⟩,
  ⟨327, 322, 6, 10, 74⟩,
  ⟨327, 324, 6, 10, 74⟩,
  ⟨327, 325, 6, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange321Keys : erdos1011PriceS9A6L5EdgeRange321Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange321Domain 321 7 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange321Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange321Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange321 {R J : Nat}
    (hR : 321 ≤ R ∧ R < 328) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange321Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange321Keys erdos1011PriceS9A6L5EdgeRange321Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange321
