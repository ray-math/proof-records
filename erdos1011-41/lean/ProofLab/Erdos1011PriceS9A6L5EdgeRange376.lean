import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange376Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange376Table : List Erdos1011PriceWitness := [
  ⟨376, 8, 6, 6, 36⟩,
  ⟨376, 16, 6, 6, 36⟩,
  ⟨376, 32, 6, 6, 36⟩,
  ⟨376, 40, 6, 8, 56⟩,
  ⟨376, 48, 6, 8, 56⟩,
  ⟨376, 64, 6, 6, 36⟩,
  ⟨376, 72, 6, 8, 56⟩,
  ⟨376, 80, 6, 8, 56⟩,
  ⟨376, 96, 6, 8, 56⟩,
  ⟨376, 104, 6, 8, 68⟩,
  ⟨376, 112, 6, 8, 68⟩,
  ⟨376, 256, 6, 6, 36⟩,
  ⟨376, 264, 6, 8, 56⟩,
  ⟨376, 272, 6, 8, 56⟩,
  ⟨376, 288, 6, 8, 56⟩,
  ⟨376, 296, 6, 8, 68⟩,
  ⟨376, 304, 6, 8, 68⟩,
  ⟨376, 320, 6, 8, 56⟩,
  ⟨376, 328, 6, 8, 68⟩,
  ⟨376, 336, 6, 8, 68⟩,
  ⟨376, 352, 4, 10, 64⟩,
  ⟨376, 360, 4, 10, 66⟩,
  ⟨376, 368, 4, 10, 66⟩,
  ⟨377, 1, 6, 4, 36⟩,
  ⟨377, 8, 6, 4, 36⟩,
  ⟨377, 9, 4, 6, 60⟩,
  ⟨377, 16, 6, 6, 36⟩,
  ⟨377, 32, 6, 6, 36⟩,
  ⟨377, 33, 4, 6, 60⟩,
  ⟨377, 40, 4, 6, 60⟩,
  ⟨377, 41, 4, 6, 72⟩,
  ⟨377, 48, 4, 6, 60⟩,
  ⟨377, 64, 6, 6, 36⟩,
  ⟨377, 65, 4, 6, 60⟩,
  ⟨377, 72, 4, 6, 60⟩,
  ⟨377, 73, 4, 6, 72⟩,
  ⟨377, 80, 4, 6, 60⟩,
  ⟨377, 96, 4, 6, 60⟩,
  ⟨377, 97, 4, 8, 72⟩,
  ⟨377, 104, 4, 8, 72⟩,
  ⟨377, 105, 4, 8, 78⟩,
  ⟨377, 112, 4, 8, 72⟩,
  ⟨377, 256, 6, 6, 36⟩,
  ⟨377, 257, 4, 6, 60⟩,
  ⟨377, 264, 4, 6, 60⟩,
  ⟨377, 265, 4, 6, 72⟩,
  ⟨377, 272, 4, 6, 60⟩,
  ⟨377, 288, 4, 6, 60⟩,
  ⟨377, 289, 4, 8, 72⟩,
  ⟨377, 296, 4, 8, 72⟩,
  ⟨377, 297, 4, 8, 78⟩,
  ⟨377, 304, 4, 8, 72⟩,
  ⟨377, 320, 4, 6, 60⟩,
  ⟨377, 321, 4, 8, 72⟩,
  ⟨377, 328, 4, 8, 72⟩,
  ⟨377, 329, 4, 8, 78⟩,
  ⟨377, 336, 4, 8, 72⟩,
  ⟨377, 352, 4, 8, 72⟩,
  ⟨377, 353, 2, 10, 80⟩,
  ⟨377, 360, 2, 10, 80⟩,
  ⟨377, 361, 2, 10, 80⟩,
  ⟨377, 368, 2, 10, 78⟩]

theorem erdos1011PriceS9A6L5EdgeRange376Keys : erdos1011PriceS9A6L5EdgeRange376Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange376Domain 376 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange376Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange376Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange376 {R J : Nat}
    (hR : 376 ≤ R ∧ R < 378) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange376Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange376Keys erdos1011PriceS9A6L5EdgeRange376Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange376
