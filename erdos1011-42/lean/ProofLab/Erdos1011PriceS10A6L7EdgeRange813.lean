import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange813Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange813Table : List Erdos1011PriceWitness := [
  ⟨813, 1, 8, 4, 50⟩,
  ⟨813, 4, 8, 6, 52⟩,
  ⟨813, 5, 8, 6, 84⟩,
  ⟨813, 8, 8, 6, 52⟩,
  ⟨813, 9, 8, 6, 82⟩,
  ⟨813, 32, 8, 4, 50⟩,
  ⟨813, 33, 8, 6, 80⟩,
  ⟨813, 36, 8, 6, 82⟩,
  ⟨813, 37, 8, 6, 100⟩,
  ⟨813, 40, 8, 6, 84⟩,
  ⟨813, 41, 8, 6, 100⟩,
  ⟨813, 256, 8, 8, 52⟩,
  ⟨813, 257, 6, 8, 82⟩,
  ⟨813, 260, 6, 8, 82⟩,
  ⟨813, 261, 6, 8, 98⟩,
  ⟨813, 264, 6, 8, 82⟩,
  ⟨813, 265, 6, 8, 96⟩,
  ⟨813, 288, 6, 8, 82⟩,
  ⟨813, 289, 6, 8, 96⟩,
  ⟨813, 292, 6, 8, 96⟩,
  ⟨813, 293, 6, 8, 102⟩,
  ⟨813, 296, 6, 8, 98⟩,
  ⟨813, 297, 6, 8, 102⟩,
  ⟨813, 512, 8, 8, 52⟩,
  ⟨813, 513, 6, 8, 82⟩,
  ⟨813, 516, 6, 8, 82⟩,
  ⟨813, 517, 6, 8, 98⟩,
  ⟨813, 520, 6, 8, 82⟩,
  ⟨813, 521, 6, 8, 96⟩,
  ⟨813, 544, 6, 8, 82⟩,
  ⟨813, 545, 6, 8, 96⟩,
  ⟨813, 548, 6, 8, 96⟩,
  ⟨813, 549, 6, 8, 102⟩,
  ⟨813, 552, 6, 8, 98⟩,
  ⟨813, 553, 6, 8, 102⟩,
  ⟨813, 768, 6, 10, 74⟩,
  ⟨813, 769, 4, 10, 90⟩,
  ⟨813, 772, 4, 10, 84⟩,
  ⟨813, 773, 4, 10, 90⟩,
  ⟨813, 776, 4, 10, 84⟩,
  ⟨813, 777, 4, 10, 88⟩,
  ⟨813, 800, 4, 10, 90⟩,
  ⟨813, 801, 4, 10, 94⟩,
  ⟨813, 804, 4, 10, 88⟩,
  ⟨813, 805, 4, 10, 88⟩,
  ⟨813, 808, 4, 10, 90⟩,
  ⟨813, 809, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange813Keys : erdos1011PriceS10A6L7EdgeRange813Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange813Domain 813 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange813Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange813Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange813 {R J : Nat}
    (hR : 813 ≤ R ∧ R < 814) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange813Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange813Keys erdos1011PriceS10A6L7EdgeRange813Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange813
