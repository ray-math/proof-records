import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange238Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 8, 6, 52⟩,
  ⟨238, 4, 8, 8, 52⟩,
  ⟨238, 8, 8, 6, 52⟩,
  ⟨238, 10, 8, 8, 84⟩,
  ⟨238, 32, 8, 6, 52⟩,
  ⟨238, 34, 8, 8, 84⟩,
  ⟨238, 36, 6, 8, 86⟩,
  ⟨238, 40, 8, 8, 86⟩,
  ⟨238, 42, 8, 8, 104⟩,
  ⟨238, 64, 8, 6, 52⟩,
  ⟨238, 66, 8, 8, 86⟩,
  ⟨238, 68, 6, 8, 86⟩,
  ⟨238, 72, 8, 8, 84⟩,
  ⟨238, 74, 8, 8, 104⟩,
  ⟨238, 128, 8, 8, 52⟩,
  ⟨238, 130, 6, 8, 86⟩,
  ⟨238, 132, 6, 10, 78⟩,
  ⟨238, 136, 6, 8, 86⟩,
  ⟨238, 138, 6, 10, 100⟩,
  ⟨238, 160, 6, 8, 86⟩,
  ⟨238, 162, 6, 10, 100⟩,
  ⟨238, 164, 6, 10, 94⟩,
  ⟨238, 168, 6, 10, 102⟩,
  ⟨238, 170, 6, 10, 106⟩,
  ⟨238, 192, 6, 8, 86⟩,
  ⟨238, 194, 6, 10, 102⟩,
  ⟨238, 196, 6, 10, 94⟩,
  ⟨238, 200, 6, 10, 100⟩,
  ⟨238, 202, 6, 10, 106⟩,
  ⟨239, 1, 6, 6, 52⟩,
  ⟨239, 2, 6, 6, 52⟩,
  ⟨239, 4, 6, 6, 52⟩,
  ⟨239, 5, 6, 8, 84⟩,
  ⟨239, 8, 6, 4, 52⟩,
  ⟨239, 9, 6, 6, 84⟩,
  ⟨239, 10, 6, 6, 84⟩,
  ⟨239, 32, 6, 4, 52⟩,
  ⟨239, 33, 6, 6, 84⟩,
  ⟨239, 34, 6, 6, 84⟩,
  ⟨239, 36, 6, 6, 84⟩,
  ⟨239, 37, 6, 8, 106⟩,
  ⟨239, 40, 6, 6, 84⟩,
  ⟨239, 41, 6, 8, 106⟩,
  ⟨239, 42, 6, 8, 106⟩,
  ⟨239, 64, 6, 6, 52⟩,
  ⟨239, 66, 6, 8, 84⟩,
  ⟨239, 68, 6, 8, 84⟩,
  ⟨239, 72, 6, 6, 84⟩,
  ⟨239, 74, 6, 8, 106⟩,
  ⟨239, 128, 6, 6, 52⟩,
  ⟨239, 129, 6, 8, 84⟩,
  ⟨239, 130, 6, 8, 84⟩,
  ⟨239, 132, 6, 8, 84⟩,
  ⟨239, 133, 4, 10, 106⟩,
  ⟨239, 136, 6, 6, 84⟩,
  ⟨239, 137, 6, 8, 106⟩,
  ⟨239, 138, 6, 8, 106⟩,
  ⟨239, 160, 6, 6, 84⟩,
  ⟨239, 161, 6, 8, 106⟩,
  ⟨239, 162, 6, 8, 106⟩,
  ⟨239, 164, 6, 8, 106⟩,
  ⟨239, 165, 4, 10, 116⟩,
  ⟨239, 168, 6, 8, 106⟩,
  ⟨239, 169, 5, 10, 120⟩,
  ⟨239, 170, 5, 10, 120⟩,
  ⟨239, 192, 6, 8, 84⟩,
  ⟨239, 194, 4, 10, 106⟩,
  ⟨239, 196, 4, 10, 104⟩,
  ⟨239, 200, 6, 8, 106⟩,
  ⟨239, 202, 4, 10, 116⟩,
  ⟨240, 16, 10, 8, 40⟩,
  ⟨240, 32, 10, 10, 40⟩,
  ⟨240, 64, 10, 8, 40⟩,
  ⟨240, 80, 10, 10, 60⟩,
  ⟨240, 128, 10, 10, 40⟩,
  ⟨240, 144, 8, 10, 62⟩,
  ⟨240, 160, 8, 12, 60⟩,
  ⟨240, 192, 8, 10, 62⟩,
  ⟨240, 208, 8, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange238Keys : erdos1011PriceS10A6L7EdgeRange238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange238Domain 238 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange238Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange238Keys erdos1011PriceS10A6L7EdgeRange238Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange238
