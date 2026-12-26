import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange227Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange227Table : List Erdos1011PriceWitness := [
  ⟨227, 1, 8, 8, 46⟩,
  ⟨227, 2, 8, 8, 46⟩,
  ⟨227, 32, 8, 8, 46⟩,
  ⟨227, 33, 8, 10, 72⟩,
  ⟨227, 34, 8, 8, 72⟩,
  ⟨227, 64, 8, 8, 46⟩,
  ⟨227, 66, 8, 10, 72⟩,
  ⟨227, 128, 8, 8, 46⟩,
  ⟨227, 129, 8, 10, 72⟩,
  ⟨227, 130, 8, 10, 72⟩,
  ⟨227, 160, 8, 10, 72⟩,
  ⟨227, 161, 8, 10, 86⟩,
  ⟨227, 162, 8, 10, 84⟩,
  ⟨227, 192, 8, 10, 72⟩,
  ⟨227, 194, 8, 10, 86⟩,
  ⟨228, 4, 10, 8, 40⟩,
  ⟨228, 32, 10, 10, 40⟩,
  ⟨228, 36, 10, 10, 60⟩,
  ⟨228, 64, 10, 10, 40⟩,
  ⟨228, 68, 10, 10, 60⟩,
  ⟨228, 128, 10, 10, 40⟩,
  ⟨228, 132, 8, 10, 62⟩,
  ⟨228, 160, 8, 10, 62⟩,
  ⟨228, 164, 8, 12, 64⟩,
  ⟨228, 192, 8, 10, 62⟩,
  ⟨228, 196, 8, 12, 64⟩,
  ⟨229, 1, 10, 8, 48⟩,
  ⟨229, 4, 10, 6, 48⟩,
  ⟨229, 5, 8, 8, 76⟩,
  ⟨229, 32, 8, 8, 50⟩,
  ⟨229, 33, 8, 8, 76⟩,
  ⟨229, 36, 8, 8, 74⟩,
  ⟨229, 37, 8, 10, 86⟩,
  ⟨229, 64, 8, 10, 48⟩,
  ⟨229, 68, 8, 10, 74⟩,
  ⟨229, 128, 8, 10, 48⟩,
  ⟨229, 129, 8, 10, 74⟩,
  ⟨229, 132, 8, 10, 74⟩,
  ⟨229, 133, 8, 10, 86⟩,
  ⟨229, 160, 8, 10, 74⟩,
  ⟨229, 161, 8, 10, 86⟩,
  ⟨229, 164, 8, 10, 84⟩,
  ⟨229, 165, 8, 10, 84⟩,
  ⟨229, 192, 8, 10, 74⟩,
  ⟨229, 196, 8, 10, 86⟩,
  ⟨230, 2, 8, 8, 48⟩,
  ⟨230, 4, 8, 8, 48⟩,
  ⟨230, 32, 8, 8, 48⟩,
  ⟨230, 34, 8, 8, 74⟩,
  ⟨230, 36, 8, 10, 72⟩,
  ⟨230, 64, 8, 8, 48⟩,
  ⟨230, 66, 8, 8, 76⟩,
  ⟨230, 68, 8, 8, 74⟩,
  ⟨230, 128, 8, 10, 46⟩,
  ⟨230, 130, 8, 10, 72⟩,
  ⟨230, 132, 8, 10, 72⟩,
  ⟨230, 160, 8, 10, 72⟩,
  ⟨230, 162, 8, 10, 84⟩,
  ⟨230, 164, 6, 10, 80⟩,
  ⟨230, 192, 8, 10, 72⟩,
  ⟨230, 194, 8, 10, 86⟩,
  ⟨230, 196, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange227Keys : erdos1011PriceS10A6L7EdgeRange227Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange227Domain 227 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange227Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange227Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange227 {R J : Nat}
    (hR : 227 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange227Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange227Keys erdos1011PriceS10A6L7EdgeRange227Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange227
