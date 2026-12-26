import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange115Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 10, 10, 50⟩,
  ⟨115, 2, 10, 8, 50⟩,
  ⟨115, 16, 10, 8, 50⟩,
  ⟨115, 17, 8, 10, 80⟩,
  ⟨115, 18, 8, 10, 80⟩,
  ⟨115, 32, 10, 10, 50⟩,
  ⟨115, 33, 8, 10, 80⟩,
  ⟨115, 34, 8, 10, 80⟩,
  ⟨115, 64, 10, 10, 50⟩,
  ⟨115, 66, 8, 10, 80⟩,
  ⟨115, 80, 8, 10, 80⟩,
  ⟨115, 82, 8, 10, 92⟩,
  ⟨116, 4, 10, 8, 46⟩,
  ⟨116, 16, 10, 10, 46⟩,
  ⟨116, 20, 10, 10, 68⟩,
  ⟨116, 32, 10, 12, 44⟩,
  ⟨116, 36, 10, 12, 66⟩,
  ⟨116, 64, 10, 10, 46⟩,
  ⟨116, 68, 10, 10, 66⟩,
  ⟨116, 80, 10, 10, 68⟩,
  ⟨116, 84, 10, 12, 70⟩,
  ⟨117, 1, 10, 8, 54⟩,
  ⟨117, 4, 10, 6, 52⟩,
  ⟨117, 5, 10, 8, 84⟩,
  ⟨117, 16, 10, 8, 54⟩,
  ⟨117, 17, 10, 10, 84⟩,
  ⟨117, 20, 10, 8, 84⟩,
  ⟨117, 21, 10, 10, 96⟩,
  ⟨117, 32, 10, 10, 54⟩,
  ⟨117, 33, 10, 10, 86⟩,
  ⟨117, 36, 10, 10, 84⟩,
  ⟨117, 37, 10, 10, 98⟩,
  ⟨117, 64, 10, 10, 54⟩,
  ⟨117, 68, 10, 10, 84⟩,
  ⟨117, 80, 10, 10, 86⟩,
  ⟨117, 84, 10, 10, 98⟩,
  ⟨118, 2, 10, 8, 52⟩,
  ⟨118, 4, 10, 8, 52⟩,
  ⟨118, 16, 10, 8, 52⟩,
  ⟨118, 18, 10, 10, 82⟩,
  ⟨118, 20, 10, 10, 84⟩,
  ⟨118, 32, 8, 10, 52⟩,
  ⟨118, 34, 8, 10, 78⟩,
  ⟨118, 36, 8, 10, 78⟩,
  ⟨118, 64, 10, 8, 52⟩,
  ⟨118, 66, 10, 10, 84⟩,
  ⟨118, 68, 10, 10, 82⟩,
  ⟨118, 80, 10, 10, 82⟩,
  ⟨118, 82, 10, 10, 96⟩,
  ⟨118, 84, 10, 10, 96⟩,
  ⟨119, 1, 8, 8, 56⟩,
  ⟨119, 2, 8, 8, 56⟩,
  ⟨119, 4, 8, 6, 56⟩,
  ⟨119, 5, 8, 8, 90⟩,
  ⟨119, 16, 8, 6, 56⟩,
  ⟨119, 17, 8, 8, 90⟩,
  ⟨119, 18, 8, 8, 90⟩,
  ⟨119, 20, 8, 8, 90⟩,
  ⟨119, 21, 8, 10, 110⟩,
  ⟨119, 32, 8, 8, 56⟩,
  ⟨119, 33, 8, 10, 90⟩,
  ⟨119, 34, 8, 10, 90⟩,
  ⟨119, 36, 8, 8, 90⟩,
  ⟨119, 37, 8, 10, 110⟩,
  ⟨119, 64, 8, 8, 56⟩,
  ⟨119, 66, 8, 10, 90⟩,
  ⟨119, 68, 8, 8, 90⟩,
  ⟨119, 80, 8, 8, 90⟩,
  ⟨119, 82, 8, 10, 110⟩,
  ⟨119, 84, 8, 10, 110⟩,
  ⟨120, 8, 10, 10, 44⟩,
  ⟨120, 16, 10, 10, 44⟩,
  ⟨120, 32, 10, 10, 44⟩,
  ⟨120, 40, 10, 12, 66⟩,
  ⟨120, 64, 10, 10, 44⟩,
  ⟨120, 72, 10, 10, 66⟩,
  ⟨120, 80, 10, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange115Keys : erdos1011PriceS10A6L7EdgeRange115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange115Domain 115 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange115Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 121) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange115Keys erdos1011PriceS10A6L7EdgeRange115Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange115
