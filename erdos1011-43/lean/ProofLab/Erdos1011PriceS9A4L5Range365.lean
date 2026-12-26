import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range365Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range365Table : List Erdos1011PriceWitness := [
  ⟨365, 1, 6, 2, 40⟩,
  ⟨365, 4, 6, 4, 42⟩,
  ⟨365, 5, 6, 4, 66⟩,
  ⟨365, 8, 6, 4, 42⟩,
  ⟨365, 9, 6, 4, 66⟩,
  ⟨365, 32, 6, 6, 42⟩,
  ⟨365, 33, 6, 6, 66⟩,
  ⟨365, 36, 6, 6, 68⟩,
  ⟨365, 37, 4, 6, 82⟩,
  ⟨365, 40, 6, 6, 68⟩,
  ⟨365, 41, 4, 6, 82⟩,
  ⟨365, 64, 6, 6, 42⟩,
  ⟨365, 65, 6, 6, 66⟩,
  ⟨365, 68, 6, 6, 68⟩,
  ⟨365, 69, 4, 6, 82⟩,
  ⟨365, 72, 6, 6, 68⟩,
  ⟨365, 73, 4, 6, 82⟩,
  ⟨365, 96, 4, 8, 62⟩,
  ⟨365, 97, 4, 8, 74⟩,
  ⟨365, 100, 4, 8, 72⟩,
  ⟨365, 101, 4, 8, 76⟩,
  ⟨365, 104, 4, 8, 72⟩,
  ⟨365, 105, 4, 8, 76⟩,
  ⟨365, 256, 6, 6, 42⟩,
  ⟨365, 257, 6, 6, 66⟩,
  ⟨365, 260, 6, 6, 68⟩,
  ⟨365, 261, 4, 6, 82⟩,
  ⟨365, 264, 6, 6, 68⟩,
  ⟨365, 265, 4, 6, 82⟩,
  ⟨365, 288, 4, 8, 62⟩,
  ⟨365, 289, 4, 8, 74⟩,
  ⟨365, 292, 4, 8, 72⟩,
  ⟨365, 293, 4, 8, 76⟩,
  ⟨365, 296, 4, 8, 72⟩,
  ⟨365, 297, 4, 8, 76⟩,
  ⟨365, 320, 4, 8, 62⟩,
  ⟨365, 321, 4, 8, 74⟩,
  ⟨365, 324, 4, 8, 72⟩,
  ⟨365, 325, 4, 8, 76⟩,
  ⟨365, 328, 4, 8, 72⟩,
  ⟨365, 329, 4, 8, 76⟩,
  ⟨365, 352, 3, 8, 62⟩,
  ⟨365, 353, 0, 8, 64⟩,
  ⟨365, 356, 2, 8, 60⟩,
  ⟨365, 360, 2, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range365Keys : erdos1011PriceS9A4L5Range365Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range365Domain 365 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range365Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range365Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range365 {R J : Nat}
    (hR : 365 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range365Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range365Keys erdos1011PriceS9A4L5Range365Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range365
