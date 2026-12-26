import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange435Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange435Table : List Erdos1011PriceWitness := [
  ⟨435, 1, 6, 6, 36⟩,
  ⟨435, 2, 6, 4, 36⟩,
  ⟨435, 16, 6, 4, 36⟩,
  ⟨435, 18, 4, 6, 60⟩,
  ⟨435, 32, 6, 6, 36⟩,
  ⟨435, 33, 4, 6, 60⟩,
  ⟨435, 34, 4, 6, 60⟩,
  ⟨435, 48, 4, 6, 60⟩,
  ⟨435, 50, 4, 6, 72⟩,
  ⟨435, 128, 6, 6, 36⟩,
  ⟨435, 129, 4, 6, 60⟩,
  ⟨435, 130, 4, 6, 60⟩,
  ⟨435, 144, 4, 6, 60⟩,
  ⟨435, 146, 4, 6, 72⟩,
  ⟨435, 160, 4, 6, 60⟩,
  ⟨435, 161, 4, 8, 72⟩,
  ⟨435, 162, 4, 8, 72⟩,
  ⟨435, 176, 4, 8, 72⟩,
  ⟨435, 178, 4, 8, 78⟩,
  ⟨435, 256, 6, 6, 36⟩,
  ⟨435, 257, 4, 6, 60⟩,
  ⟨435, 258, 4, 6, 60⟩,
  ⟨435, 272, 4, 6, 60⟩,
  ⟨435, 274, 4, 6, 72⟩,
  ⟨435, 288, 4, 6, 60⟩,
  ⟨435, 289, 4, 8, 72⟩,
  ⟨435, 290, 4, 8, 72⟩,
  ⟨435, 304, 4, 8, 72⟩,
  ⟨435, 306, 4, 8, 78⟩,
  ⟨435, 384, 4, 6, 60⟩,
  ⟨435, 385, 4, 8, 72⟩,
  ⟨435, 386, 4, 8, 72⟩,
  ⟨435, 400, 4, 8, 72⟩,
  ⟨435, 402, 4, 8, 78⟩,
  ⟨435, 416, 4, 8, 72⟩,
  ⟨435, 417, 2, 10, 78⟩,
  ⟨435, 418, 2, 10, 80⟩,
  ⟨435, 432, 2, 10, 80⟩,
  ⟨435, 434, 2, 10, 80⟩,
  ⟨436, 4, 8, 4, 38⟩,
  ⟨436, 16, 8, 4, 38⟩,
  ⟨436, 20, 6, 6, 60⟩,
  ⟨436, 32, 6, 8, 40⟩,
  ⟨436, 36, 6, 8, 60⟩,
  ⟨436, 48, 6, 8, 60⟩,
  ⟨436, 52, 6, 8, 68⟩,
  ⟨436, 128, 6, 8, 40⟩,
  ⟨436, 132, 6, 8, 60⟩,
  ⟨436, 144, 6, 8, 60⟩,
  ⟨436, 148, 6, 8, 68⟩,
  ⟨436, 160, 6, 8, 60⟩,
  ⟨436, 164, 6, 8, 70⟩,
  ⟨436, 176, 6, 8, 70⟩,
  ⟨436, 180, 6, 10, 68⟩,
  ⟨436, 256, 6, 8, 40⟩,
  ⟨436, 260, 6, 8, 60⟩,
  ⟨436, 272, 6, 8, 60⟩,
  ⟨436, 276, 6, 8, 68⟩,
  ⟨436, 288, 6, 8, 60⟩,
  ⟨436, 292, 6, 8, 70⟩,
  ⟨436, 304, 6, 8, 70⟩,
  ⟨436, 308, 6, 10, 68⟩,
  ⟨436, 384, 6, 8, 60⟩,
  ⟨436, 388, 6, 8, 70⟩,
  ⟨436, 400, 6, 8, 70⟩,
  ⟨436, 404, 6, 10, 68⟩,
  ⟨436, 416, 3, 10, 62⟩,
  ⟨436, 420, 2, 10, 62⟩,
  ⟨436, 432, 2, 10, 62⟩,
  ⟨436, 436, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange435Keys : erdos1011PriceS9A6L5EdgeRange435Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange435Domain 435 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange435Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange435Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange435 {R J : Nat}
    (hR : 435 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange435Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange435Keys erdos1011PriceS9A6L5EdgeRange435Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange435
