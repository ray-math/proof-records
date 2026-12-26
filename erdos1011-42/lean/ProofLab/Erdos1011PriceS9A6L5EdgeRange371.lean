import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange371Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange371Table : List Erdos1011PriceWitness := [
  ⟨371, 1, 6, 6, 36⟩,
  ⟨371, 2, 6, 4, 36⟩,
  ⟨371, 16, 6, 4, 36⟩,
  ⟨371, 18, 4, 6, 60⟩,
  ⟨371, 32, 6, 6, 36⟩,
  ⟨371, 33, 4, 6, 60⟩,
  ⟨371, 34, 4, 6, 60⟩,
  ⟨371, 48, 4, 6, 60⟩,
  ⟨371, 50, 4, 6, 72⟩,
  ⟨371, 64, 6, 6, 36⟩,
  ⟨371, 65, 4, 6, 60⟩,
  ⟨371, 66, 4, 6, 60⟩,
  ⟨371, 80, 4, 6, 60⟩,
  ⟨371, 82, 4, 6, 72⟩,
  ⟨371, 96, 4, 6, 60⟩,
  ⟨371, 97, 4, 8, 72⟩,
  ⟨371, 98, 4, 8, 72⟩,
  ⟨371, 112, 4, 8, 72⟩,
  ⟨371, 114, 4, 8, 78⟩,
  ⟨371, 256, 6, 6, 36⟩,
  ⟨371, 257, 4, 6, 60⟩,
  ⟨371, 258, 4, 6, 60⟩,
  ⟨371, 272, 4, 6, 60⟩,
  ⟨371, 274, 4, 6, 72⟩,
  ⟨371, 288, 4, 6, 60⟩,
  ⟨371, 289, 4, 8, 72⟩,
  ⟨371, 290, 4, 8, 72⟩,
  ⟨371, 304, 4, 8, 72⟩,
  ⟨371, 306, 4, 8, 78⟩,
  ⟨371, 320, 4, 6, 60⟩,
  ⟨371, 321, 4, 8, 72⟩,
  ⟨371, 322, 4, 8, 72⟩,
  ⟨371, 336, 4, 8, 72⟩,
  ⟨371, 338, 4, 8, 78⟩,
  ⟨371, 352, 4, 8, 72⟩,
  ⟨371, 353, 2, 10, 78⟩,
  ⟨371, 354, 2, 10, 80⟩,
  ⟨371, 368, 2, 10, 80⟩,
  ⟨371, 370, 2, 10, 80⟩,
  ⟨372, 4, 8, 4, 38⟩,
  ⟨372, 16, 8, 4, 38⟩,
  ⟨372, 20, 6, 6, 60⟩,
  ⟨372, 32, 6, 8, 40⟩,
  ⟨372, 36, 6, 8, 60⟩,
  ⟨372, 48, 6, 8, 60⟩,
  ⟨372, 52, 6, 8, 68⟩,
  ⟨372, 64, 6, 8, 40⟩,
  ⟨372, 68, 6, 8, 60⟩,
  ⟨372, 80, 6, 8, 60⟩,
  ⟨372, 84, 6, 8, 68⟩,
  ⟨372, 96, 6, 8, 60⟩,
  ⟨372, 100, 6, 8, 70⟩,
  ⟨372, 112, 6, 8, 70⟩,
  ⟨372, 116, 6, 10, 68⟩,
  ⟨372, 256, 6, 8, 40⟩,
  ⟨372, 260, 6, 8, 60⟩,
  ⟨372, 272, 6, 8, 60⟩,
  ⟨372, 276, 6, 8, 68⟩,
  ⟨372, 288, 6, 8, 60⟩,
  ⟨372, 292, 6, 8, 70⟩,
  ⟨372, 304, 6, 8, 70⟩,
  ⟨372, 308, 6, 10, 68⟩,
  ⟨372, 320, 6, 8, 60⟩,
  ⟨372, 324, 6, 8, 70⟩,
  ⟨372, 336, 6, 8, 70⟩,
  ⟨372, 340, 6, 10, 68⟩,
  ⟨372, 352, 3, 10, 62⟩,
  ⟨372, 356, 2, 10, 62⟩,
  ⟨372, 368, 2, 10, 62⟩,
  ⟨372, 372, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange371Keys : erdos1011PriceS9A6L5EdgeRange371Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange371Domain 371 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange371Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange371Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange371 {R J : Nat}
    (hR : 371 ≤ R ∧ R < 373) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange371Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange371Keys erdos1011PriceS9A6L5EdgeRange371Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange371
