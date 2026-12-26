import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range373Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range373Table : List Erdos1011PriceWitness := [
  ⟨373, 1, 6, 4, 42⟩,
  ⟨373, 4, 6, 2, 40⟩,
  ⟨373, 5, 6, 4, 66⟩,
  ⟨373, 16, 6, 4, 42⟩,
  ⟨373, 20, 6, 4, 66⟩,
  ⟨373, 32, 6, 6, 42⟩,
  ⟨373, 33, 6, 6, 68⟩,
  ⟨373, 36, 6, 6, 66⟩,
  ⟨373, 37, 5, 6, 82⟩,
  ⟨373, 48, 6, 6, 68⟩,
  ⟨373, 52, 5, 6, 82⟩,
  ⟨373, 64, 6, 6, 42⟩,
  ⟨373, 65, 6, 6, 68⟩,
  ⟨373, 68, 6, 6, 66⟩,
  ⟨373, 69, 5, 6, 82⟩,
  ⟨373, 80, 6, 6, 68⟩,
  ⟨373, 84, 5, 6, 82⟩,
  ⟨373, 96, 4, 8, 64⟩,
  ⟨373, 97, 4, 8, 76⟩,
  ⟨373, 100, 4, 8, 76⟩,
  ⟨373, 101, 4, 8, 82⟩,
  ⟨373, 112, 4, 8, 76⟩,
  ⟨373, 116, 4, 8, 82⟩,
  ⟨373, 256, 6, 6, 42⟩,
  ⟨373, 257, 6, 6, 68⟩,
  ⟨373, 260, 6, 6, 66⟩,
  ⟨373, 261, 5, 6, 82⟩,
  ⟨373, 272, 6, 6, 68⟩,
  ⟨373, 276, 5, 6, 82⟩,
  ⟨373, 288, 4, 8, 64⟩,
  ⟨373, 289, 4, 8, 76⟩,
  ⟨373, 292, 4, 8, 76⟩,
  ⟨373, 293, 4, 8, 82⟩,
  ⟨373, 304, 4, 8, 76⟩,
  ⟨373, 308, 4, 8, 82⟩,
  ⟨373, 320, 4, 8, 64⟩,
  ⟨373, 321, 4, 8, 76⟩,
  ⟨373, 324, 4, 8, 76⟩,
  ⟨373, 325, 4, 8, 82⟩,
  ⟨373, 336, 4, 8, 76⟩,
  ⟨373, 340, 4, 8, 82⟩,
  ⟨373, 352, 3, 10, 68⟩,
  ⟨373, 353, 2, 10, 68⟩,
  ⟨373, 356, 0, 10, 72⟩,
  ⟨373, 357, 0, 10, 66⟩,
  ⟨373, 368, 2, 10, 68⟩,
  ⟨373, 372, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range373Keys : erdos1011PriceS9A5L5Range373Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range373Domain 373 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range373Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range373Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range373 {R J : Nat}
    (hR : 373 ≤ R ∧ R < 374) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range373Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range373Keys erdos1011PriceS9A5L5Range373Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range373
