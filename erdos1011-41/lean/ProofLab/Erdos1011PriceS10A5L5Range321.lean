import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range321Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range321Table : List Erdos1011PriceWitness := [
  ⟨321, 1, 10, 10, 30⟩,
  ⟨321, 64, 10, 10, 30⟩,
  ⟨321, 65, 10, 10, 40⟩,
  ⟨321, 256, 10, 10, 30⟩,
  ⟨321, 257, 10, 10, 40⟩,
  ⟨321, 320, 8, 10, 40⟩,
  ⟨321, 321, 0, 10, 30⟩,
  ⟨322, 2, 10, 10, 30⟩,
  ⟨322, 64, 10, 10, 30⟩,
  ⟨322, 66, 10, 10, 40⟩,
  ⟨322, 256, 10, 10, 30⟩,
  ⟨322, 258, 10, 10, 40⟩,
  ⟨322, 320, 8, 10, 40⟩,
  ⟨322, 322, 0, 10, 30⟩,
  ⟨323, 1, 10, 10, 40⟩,
  ⟨323, 2, 10, 10, 40⟩,
  ⟨323, 64, 10, 10, 40⟩,
  ⟨323, 65, 10, 10, 60⟩,
  ⟨323, 66, 10, 10, 60⟩,
  ⟨323, 256, 10, 10, 40⟩,
  ⟨323, 257, 10, 10, 60⟩,
  ⟨323, 258, 10, 10, 60⟩,
  ⟨323, 320, 8, 10, 60⟩,
  ⟨323, 321, 8, 10, 58⟩,
  ⟨323, 322, 8, 10, 58⟩,
  ⟨324, 4, 10, 10, 30⟩,
  ⟨324, 64, 10, 10, 30⟩,
  ⟨324, 68, 10, 10, 40⟩,
  ⟨324, 256, 10, 10, 30⟩,
  ⟨324, 260, 10, 10, 40⟩,
  ⟨324, 320, 8, 10, 40⟩,
  ⟨324, 324, 0, 10, 30⟩,
  ⟨325, 1, 10, 8, 40⟩,
  ⟨325, 4, 10, 8, 40⟩,
  ⟨325, 5, 10, 10, 60⟩,
  ⟨325, 64, 10, 10, 40⟩,
  ⟨325, 65, 10, 10, 60⟩,
  ⟨325, 68, 10, 10, 60⟩,
  ⟨325, 69, 10, 10, 60⟩,
  ⟨325, 256, 10, 10, 40⟩,
  ⟨325, 257, 10, 10, 60⟩,
  ⟨325, 260, 10, 10, 60⟩,
  ⟨325, 261, 10, 10, 60⟩,
  ⟨325, 320, 8, 10, 56⟩,
  ⟨325, 321, 8, 10, 56⟩,
  ⟨325, 324, 8, 10, 56⟩,
  ⟨325, 325, 0, 10, 40⟩,
  ⟨326, 2, 10, 10, 40⟩,
  ⟨326, 4, 10, 10, 40⟩,
  ⟨326, 64, 10, 10, 40⟩,
  ⟨326, 66, 10, 10, 60⟩,
  ⟨326, 68, 10, 10, 60⟩,
  ⟨326, 256, 10, 10, 40⟩,
  ⟨326, 258, 10, 10, 60⟩,
  ⟨326, 260, 10, 10, 60⟩,
  ⟨326, 320, 8, 10, 60⟩,
  ⟨326, 322, 8, 10, 58⟩,
  ⟨326, 324, 8, 10, 58⟩,
  ⟨327, 1, 10, 8, 50⟩,
  ⟨327, 2, 10, 10, 50⟩,
  ⟨327, 4, 10, 8, 50⟩,
  ⟨327, 5, 8, 10, 80⟩,
  ⟨327, 64, 10, 10, 50⟩,
  ⟨327, 65, 8, 10, 78⟩,
  ⟨327, 66, 8, 10, 76⟩,
  ⟨327, 68, 8, 10, 78⟩,
  ⟨327, 69, 8, 10, 86⟩,
  ⟨327, 256, 10, 10, 50⟩,
  ⟨327, 257, 8, 10, 78⟩,
  ⟨327, 258, 8, 10, 76⟩,
  ⟨327, 260, 8, 10, 78⟩,
  ⟨327, 261, 8, 10, 86⟩,
  ⟨327, 320, 8, 10, 76⟩,
  ⟨327, 321, 8, 10, 84⟩,
  ⟨327, 322, 8, 10, 82⟩,
  ⟨327, 324, 8, 10, 84⟩,
  ⟨327, 325, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range321Keys : erdos1011PriceS10A5L5Range321Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range321Domain 321 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range321Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range321Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range321 {R J : Nat}
    (hR : 321 ≤ R ∧ R < 328) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range321Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range321Keys erdos1011PriceS10A5L5Range321Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range321
