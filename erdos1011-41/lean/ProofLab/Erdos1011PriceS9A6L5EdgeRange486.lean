import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange486Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange486Table : List Erdos1011PriceWitness := [
  ⟨486, 2, 4, 4, 32⟩,
  ⟨486, 4, 4, 4, 32⟩,
  ⟨486, 32, 4, 4, 32⟩,
  ⟨486, 34, 4, 6, 50⟩,
  ⟨486, 36, 4, 6, 50⟩,
  ⟨486, 64, 4, 4, 32⟩,
  ⟨486, 66, 4, 6, 50⟩,
  ⟨486, 68, 4, 6, 50⟩,
  ⟨486, 96, 4, 6, 50⟩,
  ⟨486, 98, 4, 6, 64⟩,
  ⟨486, 100, 4, 6, 64⟩,
  ⟨486, 128, 4, 4, 32⟩,
  ⟨486, 130, 4, 6, 50⟩,
  ⟨486, 132, 4, 6, 50⟩,
  ⟨486, 160, 4, 6, 50⟩,
  ⟨486, 162, 4, 6, 64⟩,
  ⟨486, 164, 4, 6, 64⟩,
  ⟨486, 192, 4, 6, 50⟩,
  ⟨486, 194, 4, 6, 64⟩,
  ⟨486, 196, 4, 6, 64⟩,
  ⟨486, 224, 3, 8, 64⟩,
  ⟨486, 226, 3, 9, 71⟩,
  ⟨486, 228, 3, 9, 71⟩,
  ⟨486, 256, 4, 4, 32⟩,
  ⟨486, 258, 4, 6, 50⟩,
  ⟨486, 260, 4, 6, 50⟩,
  ⟨486, 288, 4, 6, 50⟩,
  ⟨486, 290, 4, 6, 64⟩,
  ⟨486, 292, 4, 6, 64⟩,
  ⟨486, 320, 4, 6, 50⟩,
  ⟨486, 322, 4, 6, 64⟩,
  ⟨486, 324, 4, 6, 64⟩,
  ⟨486, 352, 3, 8, 64⟩,
  ⟨486, 354, 3, 9, 71⟩,
  ⟨486, 356, 3, 9, 71⟩,
  ⟨486, 384, 4, 6, 50⟩,
  ⟨486, 386, 4, 6, 64⟩,
  ⟨486, 388, 4, 6, 64⟩,
  ⟨486, 416, 3, 8, 64⟩,
  ⟨486, 418, 3, 9, 71⟩,
  ⟨486, 420, 3, 9, 71⟩,
  ⟨486, 448, 3, 8, 64⟩,
  ⟨486, 450, 3, 9, 71⟩,
  ⟨486, 452, 3, 9, 71⟩,
  ⟨486, 480, 2, 10, 66⟩,
  ⟨486, 482, 0, 10, 70⟩,
  ⟨486, 484, 0, 10, 70⟩]

theorem erdos1011PriceS9A6L5EdgeRange486Keys : erdos1011PriceS9A6L5EdgeRange486Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange486Domain 486 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange486Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange486Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange486 {R J : Nat}
    (hR : 486 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange486Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange486Keys erdos1011PriceS9A6L5EdgeRange486Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange486
