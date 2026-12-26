import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange197Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 10, 6, 38⟩,
  ⟨197, 4, 10, 6, 38⟩,
  ⟨197, 5, 8, 8, 56⟩,
  ⟨197, 64, 8, 10, 38⟩,
  ⟨197, 65, 8, 10, 56⟩,
  ⟨197, 68, 8, 10, 56⟩,
  ⟨197, 69, 8, 10, 58⟩,
  ⟨197, 128, 8, 10, 38⟩,
  ⟨197, 129, 8, 10, 56⟩,
  ⟨197, 132, 8, 10, 56⟩,
  ⟨197, 133, 8, 10, 58⟩,
  ⟨197, 192, 6, 10, 52⟩,
  ⟨197, 193, 6, 10, 56⟩,
  ⟨197, 196, 6, 10, 56⟩,
  ⟨197, 197, 0, 12, 48⟩,
  ⟨198, 2, 8, 8, 36⟩,
  ⟨198, 4, 8, 8, 36⟩,
  ⟨198, 64, 8, 8, 36⟩,
  ⟨198, 66, 8, 10, 54⟩,
  ⟨198, 68, 8, 10, 54⟩,
  ⟨198, 128, 8, 8, 36⟩,
  ⟨198, 130, 8, 10, 54⟩,
  ⟨198, 132, 8, 10, 54⟩,
  ⟨198, 192, 6, 10, 54⟩,
  ⟨198, 194, 6, 10, 58⟩,
  ⟨198, 196, 6, 10, 58⟩,
  ⟨199, 1, 8, 6, 40⟩,
  ⟨199, 2, 8, 8, 40⟩,
  ⟨199, 4, 8, 6, 40⟩,
  ⟨199, 5, 6, 8, 64⟩,
  ⟨199, 64, 8, 8, 40⟩,
  ⟨199, 65, 6, 8, 64⟩,
  ⟨199, 66, 6, 8, 64⟩,
  ⟨199, 68, 6, 8, 64⟩,
  ⟨199, 69, 6, 8, 74⟩,
  ⟨199, 128, 8, 8, 40⟩,
  ⟨199, 129, 6, 8, 64⟩,
  ⟨199, 130, 6, 8, 64⟩,
  ⟨199, 132, 6, 8, 64⟩,
  ⟨199, 133, 6, 8, 74⟩,
  ⟨199, 192, 6, 8, 64⟩,
  ⟨199, 193, 6, 10, 74⟩,
  ⟨199, 194, 6, 10, 74⟩,
  ⟨199, 196, 6, 10, 74⟩,
  ⟨199, 197, 6, 10, 74⟩,
  ⟨200, 8, 10, 8, 28⟩,
  ⟨200, 64, 10, 10, 30⟩,
  ⟨200, 72, 10, 10, 40⟩,
  ⟨200, 128, 10, 10, 30⟩,
  ⟨200, 136, 10, 10, 40⟩,
  ⟨200, 192, 6, 12, 40⟩,
  ⟨200, 200, 0, 12, 36⟩,
  ⟨201, 1, 10, 6, 38⟩,
  ⟨201, 8, 10, 6, 38⟩,
  ⟨201, 9, 8, 8, 56⟩,
  ⟨201, 64, 8, 10, 38⟩,
  ⟨201, 65, 8, 10, 56⟩,
  ⟨201, 72, 8, 10, 56⟩,
  ⟨201, 73, 8, 10, 58⟩,
  ⟨201, 128, 8, 10, 38⟩,
  ⟨201, 129, 8, 10, 56⟩,
  ⟨201, 136, 8, 10, 56⟩,
  ⟨201, 137, 8, 10, 58⟩,
  ⟨201, 192, 6, 10, 52⟩,
  ⟨201, 193, 6, 10, 56⟩,
  ⟨201, 200, 6, 10, 56⟩,
  ⟨201, 201, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange197Keys : erdos1011PriceS9A6L5EdgeRange197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange197Domain 197 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange197Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange197Keys erdos1011PriceS9A6L5EdgeRange197Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange197
