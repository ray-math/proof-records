import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange158Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange158Table : List Erdos1011PriceWitness := [
  ⟨158, 2, 8, 8, 46⟩,
  ⟨158, 4, 8, 8, 46⟩,
  ⟨158, 8, 8, 8, 46⟩,
  ⟨158, 10, 8, 10, 72⟩,
  ⟨158, 16, 8, 8, 46⟩,
  ⟨158, 18, 8, 8, 72⟩,
  ⟨158, 20, 8, 10, 72⟩,
  ⟨158, 128, 8, 8, 46⟩,
  ⟨158, 130, 8, 10, 72⟩,
  ⟨158, 132, 8, 10, 72⟩,
  ⟨158, 136, 8, 10, 72⟩,
  ⟨158, 138, 8, 10, 86⟩,
  ⟨158, 144, 8, 10, 72⟩,
  ⟨158, 146, 8, 10, 84⟩,
  ⟨158, 148, 8, 10, 86⟩,
  ⟨159, 1, 8, 6, 48⟩,
  ⟨159, 2, 8, 8, 48⟩,
  ⟨159, 4, 8, 8, 48⟩,
  ⟨159, 5, 6, 8, 80⟩,
  ⟨159, 8, 8, 8, 48⟩,
  ⟨159, 9, 6, 8, 80⟩,
  ⟨159, 10, 6, 8, 80⟩,
  ⟨159, 16, 8, 6, 48⟩,
  ⟨159, 17, 6, 8, 80⟩,
  ⟨159, 18, 6, 8, 80⟩,
  ⟨159, 20, 6, 8, 80⟩,
  ⟨159, 21, 6, 8, 96⟩,
  ⟨159, 128, 8, 8, 48⟩,
  ⟨159, 129, 6, 8, 80⟩,
  ⟨159, 130, 6, 8, 80⟩,
  ⟨159, 132, 6, 8, 80⟩,
  ⟨159, 133, 6, 10, 96⟩,
  ⟨159, 136, 6, 8, 80⟩,
  ⟨159, 137, 6, 10, 96⟩,
  ⟨159, 138, 6, 10, 96⟩,
  ⟨159, 144, 6, 8, 80⟩,
  ⟨159, 145, 6, 8, 96⟩,
  ⟨159, 146, 6, 10, 96⟩,
  ⟨159, 148, 6, 10, 96⟩,
  ⟨159, 149, 6, 10, 102⟩,
  ⟨160, 32, 10, 10, 28⟩,
  ⟨160, 128, 10, 12, 22⟩,
  ⟨160, 160, 0, 12, 24⟩,
  ⟨161, 1, 10, 8, 36⟩,
  ⟨161, 32, 10, 8, 36⟩,
  ⟨161, 33, 10, 10, 46⟩,
  ⟨161, 128, 8, 12, 32⟩,
  ⟨161, 129, 8, 12, 42⟩,
  ⟨161, 160, 8, 12, 42⟩,
  ⟨161, 161, 0, 12, 36⟩,
  ⟨162, 2, 10, 10, 34⟩,
  ⟨162, 32, 10, 10, 34⟩,
  ⟨162, 34, 10, 10, 44⟩,
  ⟨162, 128, 10, 12, 32⟩,
  ⟨162, 130, 8, 12, 44⟩,
  ⟨162, 160, 8, 12, 44⟩,
  ⟨162, 162, 0, 12, 36⟩,
  ⟨163, 1, 10, 8, 42⟩,
  ⟨163, 2, 10, 10, 42⟩,
  ⟨163, 32, 10, 8, 40⟩,
  ⟨163, 33, 10, 10, 62⟩,
  ⟨163, 34, 10, 10, 62⟩,
  ⟨163, 128, 8, 10, 42⟩,
  ⟨163, 129, 8, 10, 60⟩,
  ⟨163, 130, 8, 12, 58⟩,
  ⟨163, 160, 8, 10, 60⟩,
  ⟨163, 161, 8, 12, 64⟩,
  ⟨163, 162, 8, 12, 62⟩,
  ⟨164, 4, 10, 10, 34⟩,
  ⟨164, 32, 10, 10, 34⟩,
  ⟨164, 36, 10, 10, 44⟩,
  ⟨164, 128, 10, 12, 32⟩,
  ⟨164, 132, 8, 12, 44⟩,
  ⟨164, 160, 8, 12, 44⟩,
  ⟨164, 164, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange158Keys : erdos1011PriceS10A6L7EdgeRange158Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange158Domain 158 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange158Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange158Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange158 {R J : Nat}
    (hR : 158 ≤ R ∧ R < 165) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange158Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange158Keys erdos1011PriceS10A6L7EdgeRange158Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange158
