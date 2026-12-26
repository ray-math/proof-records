import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange215Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 8, 8, 54⟩,
  ⟨215, 2, 8, 8, 54⟩,
  ⟨215, 4, 8, 6, 54⟩,
  ⟨215, 5, 8, 8, 88⟩,
  ⟨215, 16, 8, 4, 52⟩,
  ⟨215, 17, 8, 8, 86⟩,
  ⟨215, 18, 8, 8, 86⟩,
  ⟨215, 20, 8, 6, 86⟩,
  ⟨215, 21, 8, 8, 106⟩,
  ⟨215, 64, 8, 6, 54⟩,
  ⟨215, 66, 8, 8, 88⟩,
  ⟨215, 68, 8, 8, 86⟩,
  ⟨215, 80, 8, 6, 86⟩,
  ⟨215, 82, 8, 8, 106⟩,
  ⟨215, 84, 8, 8, 104⟩,
  ⟨215, 128, 8, 8, 54⟩,
  ⟨215, 129, 6, 10, 86⟩,
  ⟨215, 130, 6, 10, 86⟩,
  ⟨215, 132, 8, 8, 88⟩,
  ⟨215, 133, 6, 10, 102⟩,
  ⟨215, 144, 8, 8, 86⟩,
  ⟨215, 145, 6, 10, 102⟩,
  ⟨215, 146, 6, 10, 102⟩,
  ⟨215, 148, 8, 8, 106⟩,
  ⟨215, 149, 6, 10, 108⟩,
  ⟨215, 192, 8, 8, 88⟩,
  ⟨215, 194, 6, 10, 102⟩,
  ⟨215, 196, 8, 10, 106⟩,
  ⟨215, 208, 8, 8, 106⟩,
  ⟨215, 210, 6, 10, 108⟩,
  ⟨215, 212, 8, 10, 110⟩,
  ⟨216, 8, 10, 10, 42⟩,
  ⟨216, 16, 10, 8, 42⟩,
  ⟨216, 64, 10, 8, 40⟩,
  ⟨216, 72, 10, 10, 62⟩,
  ⟨216, 80, 10, 10, 62⟩,
  ⟨216, 128, 8, 10, 42⟩,
  ⟨216, 136, 8, 12, 58⟩,
  ⟨216, 144, 8, 10, 60⟩,
  ⟨216, 192, 8, 10, 60⟩,
  ⟨216, 200, 8, 12, 62⟩,
  ⟨216, 208, 8, 12, 64⟩,
  ⟨217, 1, 8, 8, 48⟩,
  ⟨217, 8, 8, 8, 48⟩,
  ⟨217, 9, 8, 10, 72⟩,
  ⟨217, 16, 8, 8, 48⟩,
  ⟨217, 17, 8, 8, 74⟩,
  ⟨217, 64, 8, 8, 48⟩,
  ⟨217, 72, 8, 8, 74⟩,
  ⟨217, 80, 8, 8, 76⟩,
  ⟨217, 128, 8, 10, 46⟩,
  ⟨217, 129, 8, 10, 72⟩,
  ⟨217, 136, 8, 10, 72⟩,
  ⟨217, 137, 6, 10, 80⟩,
  ⟨217, 144, 8, 10, 72⟩,
  ⟨217, 145, 8, 10, 84⟩,
  ⟨217, 192, 8, 10, 72⟩,
  ⟨217, 200, 8, 10, 84⟩,
  ⟨217, 208, 8, 10, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange215Keys : erdos1011PriceS10A6L7EdgeRange215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange215Domain 215 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange215Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange215Keys erdos1011PriceS10A6L7EdgeRange215Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange215
