"use client";
import { useRouter } from "next/navigation";
import { useEffect } from "react";
export function Live() {
  const r = useRouter();
  useEffect(() => { const t = setInterval(() => document.visibilityState === "visible" && r.refresh(), 4000); return () => clearInterval(t); }, [r]);
  return <>Agents working now</>;
}
