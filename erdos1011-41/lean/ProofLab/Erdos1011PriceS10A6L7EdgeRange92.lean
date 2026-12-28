import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange92Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange92Table : List Erdos1011PriceWitness := [
  ⟨92, 4, 10, 10, 46⟩,
  ⟨92, 8, 10, 12, 44⟩,
  ⟨92, 16, 10, 10, 46⟩,
  ⟨92, 20, 10, 10, 68⟩,
  ⟨92, 64, 10, 8, 46⟩,
  ⟨92, 68, 10, 10, 66⟩,
  ⟨92, 72, 10, 12, 66⟩,
  ⟨92, 80, 10, 10, 68⟩,
  ⟨92, 84, 10, 12, 70⟩,
  ⟨93, 1, 10, 8, 52⟩,
  ⟨93, 4, 10, 8, 52⟩,
  ⟨93, 5, 10, 10, 84⟩,
  ⟨93, 8, 8, 10, 52⟩,
  ⟨93, 9, 8, 10, 78⟩,
  ⟨93, 16, 10, 8, 52⟩,
  ⟨93, 17, 10, 10, 82⟩,
  ⟨93, 20, 10, 10, 82⟩,
  ⟨93, 21, 10, 10, 96⟩,
  ⟨93, 64, 10, 8, 52⟩,
  ⟨93, 68, 10, 10, 82⟩,
  ⟨93, 72, 8, 10, 78⟩,
  ⟨93, 80, 10, 10, 84⟩,
  ⟨93, 84, 10, 10, 96⟩,
  ⟨94, 2, 10, 8, 54⟩,
  ⟨94, 4, 10, 10, 54⟩,
  ⟨94, 8, 10, 10, 54⟩,
  ⟨94, 10, 10, 10, 86⟩,
  ⟨94, 16, 10, 8, 54⟩,
  ⟨94, 18, 10, 10, 84⟩,
  ⟨94, 20, 10, 10, 86⟩,
  ⟨94, 64, 10, 6, 52⟩,
  ⟨94, 66, 10, 8, 84⟩,
  ⟨94, 68, 10, 10, 84⟩,
  ⟨94, 72, 10, 10, 84⟩,
  ⟨94, 74, 10, 10, 98⟩,
  ⟨94, 80, 10, 8, 84⟩,
  ⟨94, 82, 10, 10, 96⟩,
  ⟨94, 84, 10, 10, 98⟩,
  ⟨95, 1, 8, 8, 56⟩,
  ⟨95, 2, 8, 8, 56⟩,
  ⟨95, 4, 8, 8, 56⟩,
  ⟨95, 5, 8, 10, 90⟩,
  ⟨95, 8, 8, 8, 56⟩,
  ⟨95, 9, 8, 10, 90⟩,
  ⟨95, 10, 8, 10, 90⟩,
  ⟨95, 16, 8, 6, 56⟩,
  ⟨95, 17, 8, 8, 90⟩,
  ⟨95, 18, 8, 8, 90⟩,
  ⟨95, 20, 8, 8, 90⟩,
  ⟨95, 21, 8, 10, 110⟩,
  ⟨95, 64, 8, 6, 56⟩,
  ⟨95, 66, 8, 8, 90⟩,
  ⟨95, 68, 8, 8, 90⟩,
  ⟨95, 72, 8, 8, 90⟩,
  ⟨95, 74, 8, 10, 110⟩,
  ⟨95, 80, 8, 8, 90⟩,
  ⟨95, 82, 8, 10, 110⟩,
  ⟨95, 84, 8, 10, 110⟩,
  ⟨96, 32, 10, 12, 28⟩,
  ⟨96, 64, 10, 12, 28⟩,
  ⟨97, 1, 10, 10, 40⟩,
  ⟨97, 32, 10, 10, 40⟩,
  ⟨97, 33, 10, 12, 50⟩,
  ⟨97, 64, 10, 12, 36⟩,
  ⟨98, 2, 10, 10, 36⟩,
  ⟨98, 32, 10, 12, 34⟩,
  ⟨98, 34, 10, 12, 46⟩,
  ⟨98, 64, 10, 10, 36⟩,
  ⟨98, 66, 10, 12, 48⟩,
  ⟨99, 1, 10, 10, 44⟩,
  ⟨99, 2, 10, 10, 44⟩,
  ⟨99, 32, 10, 10, 44⟩,
  ⟨99, 33, 10, 12, 66⟩,
  ⟨99, 34, 10, 10, 66⟩,
  ⟨99, 64, 10, 10, 44⟩,
  ⟨99, 66, 10, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange92Keys : erdos1011PriceS10A6L7EdgeRange92Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange92Domain 92 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange92Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange92Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange92 {R J : Nat}
    (hR : 92 ≤ R ∧ R < 100) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange92Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange92Keys erdos1011PriceS10A6L7EdgeRange92Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange92
